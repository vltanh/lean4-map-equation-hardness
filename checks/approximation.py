"""A small-instance implementation of the deterministic separator algorithm.

Requires scipy and numpy. The proof uses a rational LP. Here HiGHS solves
the LP numerically, and conditional expectations and code comparisons
are exact on the resulting balls. No numerical solver is trusted by Lean.
"""
from fractions import Fraction
from itertools import combinations
from math import log
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def metric(n, edges, k):
    pairs = {e: i for i, e in enumerate(combinations(range(n), 2))}
    c = np.zeros(len(pairs))
    for u, v in edges:
        c[pairs[min(u, v), max(u, v)]] = 1
    rows, cols, vals, rhs = [], [], [], []

    def row(terms, b):
        for index, a in terms:
            rows.append(len(rhs))
            cols.append(index)
            vals.append(a)
        rhs.append(b)

    for u in range(n):
        row(((j, -1) for e, j in pairs.items() if u in e), k - n)
    for u, v, w in combinations(range(n), 3):
        x, y, z = pairs[u, v], pairs[v, w], pairs[u, w]
        for i, j, l in ((x, y, z), (y, z, x), (z, x, y)):
            row(((i, 1), (j, -1), (l, -1)), 0)
    lp = linprog(c, A_ub=coo_matrix((vals, (rows, cols)), shape=(len(rhs), len(c))),
                 b_ub=rhs, bounds=(0, 1), method='highs')
    if not lp.success:
        raise ValueError(lp.message)
    d = np.zeros((n, n))
    for (u, v), i in pairs.items():
        d[u, v] = d[v, u] = lp.x[i]
    return d, lp.fun


def separator(n, edges, k):
    if n <= k:
        return [0] * n
    d, lp = metric(n, edges, k)
    radii = {0.25} | {x for x in d.flat if 0.25 < x < 0.5}

    def price(r):
        near = d <= r
        return [Fraction(int(sum(near[u] ^ near[v])), int(sum(near[u] | near[v])))
                for u, v in edges]

    score, radius, probs = min((sum(p), r, p) for r in radii for p in [price(r)])
    assert float(score) <= 4 * (1 + log(4 * k)) * lp + 1e-7
    balls = [set(np.flatnonzero(a <= radius)) for a in d]
    assert max(map(len, balls)) <= 2 * k
    remaining, unused = set(range(n)), set(range(n))
    clusters = [-1] * n
    while remaining:
        def net(i):
            ball = balls[i]
            return sum(int((u in ball) != (v in ball)) - p
                       for (u, v), p in zip(edges, probs)
                       if u in remaining and v in remaining and (u in ball or v in ball))
        cost, center = min((net(i), i) for i in unused)
        assert cost <= 0
        unused.remove(center)
        for v in remaining & balls[center]:
            clusters[v] = center
        remaining -= balls[center]
    assert sum(clusters[u] != clusters[v] for u, v in edges) <= score
    return clusters


def code_product(edges, labels):
    """exp(2|E| times the two-level cost), omitting the fixed vertex term."""
    vol = dict.fromkeys(labels, 0)
    cut = vol.copy()
    for x, y in edges:
        a, b = labels[x], labels[y]
        vol[a] += 1
        vol[b] += 1
        if a != b:
            cut[a] += 1
            cut[b] += 1
    q = sum(cut.values())
    p = Fraction(q**q)
    for a, x in cut.items():
        w = vol[a] + x
        p *= Fraction(w**w, x**(2*x))
    return p


def approximate(n, edges):
    """Vertices are numbered 0 through n-1. Drop isolated vertices first."""
    h = max(2, (2*len(edges)-1).bit_length())
    m = 1
    while (m+1) * 2**(m+1) <= h:
        m += 1
    choices = [[0] * n] + [separator(n, edges, 2**(2**i)) for i in range(m)]
    return min(choices, key=lambda labels: code_product(edges, labels))


if __name__ == "__main__":
    from hierarchy import graphs, splits
    checked = 0
    for n in range(2, 6):
        for pairs in graphs(n):
            ed = [(a.bit_length()-1, b.bit_length()-1) for a,b in pairs]
            for k in range(2,n):
                labels = separator(n, ed, k)
                optimum = min(sum(not any(s & x and s & y for s in partition) for x,y in pairs)
                              for partition in splits((1 << n)-1)
                              if all(s.bit_count() <= k for s in partition))
                assert sum(labels[u] != labels[v] for u,v in ed) <= 4*(1+log(4*k))*optimum
                checked += 1
    print(checked, "LP roundings checked against exhaustive separators")
    for n in (16, 24, 32):
        edges = [(i, (i+1)%n) for i in range(n)]
        partition = approximate(n, edges)
        assert code_product(edges, partition) <= code_product(edges, [0]*n)
        print("cycle", n, "modules", len(set(partition)))
