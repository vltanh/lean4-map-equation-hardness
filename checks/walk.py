"""Walk algorithm for regular graphs and port variant for cubic graphs. Standard library.

All decisions use integer weights. The book entropy calculation at the
end is a numerical check only. Vertices are numbered 0,...,n-1.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import log, lcm
from hierarchy import graphs, splits


def restricted(rows, remaining):
    # Missing transitions go to a self loop. Only store off-diagonal entries.
    return {i: {j: w for j, w in rows[i].items() if j in remaining}
            for i in sorted(remaining)}


def components(rows):
    unseen = set(rows)
    while unseen:
        x = min(unseen)
        unseen.remove(x)
        stack, piece = [x], {x}
        while stack:
            for v in rows[stack.pop()]:
                if v in unseen:
                    unseen.remove(v)
                    piece.add(v)
                    stack.append(v)
        yield piece


def sweeps(rows, denom, steps, cap):
    """Strict upper level sets for the lazy chain, with indivisible ties."""
    degree = {i: sum(row.values()) for i, row in rows.items()}
    assert all(d <= denom for d in degree.values())
    for x in rows:
        f = {v: int(x == v) for v in rows}
        for t in range(steps):
            part, boundary = set(), 0
            order = sorted((v for v in rows if f[v]), key=lambda v: (-f[v], v))
            for pos, i in enumerate(order[:cap]):
                boundary += degree[i] - 2*sum(w for v, w in rows[i].items() if v in part)
                part.add(i)
                if pos+1 == len(order) or f[i] != f[order[pos+1]]:
                    yield boundary, tuple(sorted(part))
            # Numerators with common denominator (2*denom)^(t+1).
            f = {i: (2*denom-degree[i])*f[i]+sum(w*f[v] for v, w in row.items())
                 for i, row in rows.items()}


def peel(rows, denom, k, factor):
    """Return component labels and the directed crossing probability."""
    cap = 4*k**5
    steps = factor*k*(k-1).bit_length()
    remaining, label = set(rows), {}
    while remaining:
        local = restricted(rows, remaining)
        chosen = next((s for s in components(local) if len(s) <= cap), None)
        if chosen is None:
            _, chosen = min(sweeps(local, denom, steps, cap),
                            key=lambda b: (Fraction(b[0], len(b[1])), -len(b[1]), b[1]))
        tag = min(chosen)
        for v in chosen:
            label[v] = tag
        remaining.difference_update(chosen)
    cost = sum(w for u in rows for v, w in rows[u].items() if label[u] != label[v])
    assert max(Counter(label.values()).values()) <= cap
    return label, Fraction(cost, denom*len(rows))


def port_step(edges, prev, k):
    """A port is an oriented crossing edge. Its mate has index xor 1."""
    ports, block = [], defaultdict(list)
    for u, v in edges:
        if prev[u] != prev[v]:
            for x in (u, v):
                block[prev[x]].append(len(ports))
                ports.append(x)
    if not ports:
        return prev.copy()
    L = lcm(*(len(C) for C in block.values()))
    rows = {}
    for C in block.values():
        for i in C:
            rows[i] = {j: L//len(C) for j in C if i != j}
            rows[i][i ^ 1] = L
    lab, y = peel(rows, 2*L, 3*k, 4*len(ports))
    choice = {}
    for name, C in block.items():
        counts = Counter(lab[i] for i in C)
        choice[name] = min(counts, key=lambda j: (-counts[j], j))
    labels = {v: (0, choice[c]) if c in choice else (1, c) for v, c in prev.items()}
    assert sum(labels[u] != labels[v] for u, v in edges) <= 3*len(ports)*y
    return labels


def refine(n, levels):
    """Nested partitions, from fine to coarse. The last one is the root."""
    out = [{v: 0 for v in range(n)}]
    for a in reversed(levels):
        out.append({v: (a[v], out[-1][v]) for v in range(n)})
    return out[::-1]


def measure(n, edges, layers):
    # Count each distinct book once, as in Refinement.tree.
    at = [{v: v for v in range(n)}] + layers
    exit_counts = []
    for lab in at:
        count = Counter()
        for u, v in edges:
            if lab[u] != lab[v]:
                count[lab[u]] += 1
                count[lab[v]] += 1
        exit_counts.append(count)
    entropy = 0.
    for i in range(1, len(at)):
        children = {a: at[i][v] for v, a in at[i-1].items()}
        weights = defaultdict(list)
        for c, par in children.items():
            weights[par].append(exit_counts[i-1][c])
        for par, w in weights.items():
            if i > 1 and len(w) == 1:
                # Same leaf set as its unique child. Retain the bottom book
                # even when there is just one direct vertex symbol.
                continue
            w.append(exit_counts[i][par])
            total = sum(w)
            entropy += sum(a*log(total/a) for a in w if a)
    return entropy/(2*len(edges))


def hierarchy(n, edges, port=False):
    rows = {v: {} for v in range(n)}
    for u, v in edges:
        assert u != v and v not in rows[u]
        rows[u][v] = rows[v][u] = 1
    degree = len(rows[0])
    assert degree > 0 and all(len(N) == degree for N in rows.values())
    if port and degree != 3:
        raise ValueError("The port variant assumes a cubic graph.")
    prev = {v: v for v in rows}
    t, levels, C, Z = 1, [], Fraction(0), Fraction(0)
    while (k := 1 << t) < n:
        if port:
            a = port_step(edges, prev, k)
        else:
            a, _ = peel(rows, degree, k, 2*degree)
        c = Fraction(sum(a[u] != a[v] for u, v in edges), len(edges))
        C += t*c
        Z += t*c*c
        assert max(Counter(a.values()).values()) <= (k**20 if port else 4*k**5)
        levels.append(a)
        prev, t = a, 2*t
    layers = refine(n, levels)
    L = measure(n, edges, layers)
    assert C*C <= (t-1)*Z
    assert L <= 1+log(2)*((21+42*C) if port else (8+12*C)) + 1e-10
    return layers, L, C, Z


def pairs():
    """All ordered pairs of partitions on K3,3, including incompatible cuts.
    Compare a direct book sum with an independent expansion by leaf sets."""
    edges = [(u, v) for u in range(3) for v in range(3, 6)]
    parts = [{v: s for s in p for v in range(6) if s >> v & 1} for p in splits(63)]
    cut = {s: sum(((s >> u) ^ (s >> v)) & 1 for u, v in edges) for s in range(1, 64)}

    def f(x):
        return x*log(x) if x else 0.

    checked = 0
    for a in parts:
        for b in parts:
            layers = refine(6, [a, b])
            books = {63} | set(b.values()) | {a[v] & b[v] for v in a}
            together = Counter()
            for u, v in edges:
                common = [s for s in books if s >> u & 1 and s >> v & 1]
                ancestor = min(common, key=int.bit_count)
                together[ancestor] += 2
                first = next(i for i, lab in enumerate(layers) if lab[u] == lab[v])
                actual = sum(1 for s in books if s >> u & 1 and not s >> v & 1)
                assert actual <= first <= (a[u] != a[v]) + 2*(b[u] != b[v])
                assert set(w for w in a if layers[first][w] == layers[first][u]) == {
                    w for w in a if ancestor >> w & 1}
            expanded = (sum(f(2*cut[s]+together[s])-2*f(cut[s]) for s in books)
                        - 6*f(3))/18
            assert abs(expanded - measure(6, edges, layers)) < 1e-12
            checked += 1
    return checked


def small():
    checked = 0
    for n in range(3, 6):
        for edges in graphs(n):
            rows = {v: {} for v in range(n)}
            for x, y in edges:
                u, v = x.bit_length()-1, y.bit_length()-1
                rows[u][v] = rows[v][u] = 1
            if max(map(len, rows.values())) > 3:
                continue
            # Check the sweep implementation without the zero-cut shortcut.
            best = Fraction(2)
            for b, S in sweeps(rows, 3, 12, n-1):
                assert b == sum(1 for u in S for v in rows[u] if v not in S)
                best = min(best, Fraction(b, 3*len(S)))
            optimum = min(Fraction(sum(1 for u in S for v in rows[u] if v not in S),
                                   3*len(S))
                          for size in (1, 2) for S in combinations(range(n), size))
            assert best*best <= 49*optimum
            checked += 1
    return checked


def port_check():
    # All current and reference partitions on K3,3. Check exact comparison
    # with the least beta allowed by the internal cut inequalities.
    edges = [(i, j) for i in range(3) for j in range(3, 6)]
    parts = [{v: s for s in a for v in range(6) if s >> v & 1} for a in splits(63)]
    checked = 0
    for a in parts:
        cross = [(u, v) for u, v in edges if a[u] != a[v]]
        ports = defaultdict(list)
        for edge in cross:
            for u in edge:
                ports[a[u]].append(u)
        beta = Fraction(0)
        for b, C in ports.items():
            for s in range(64):
                m = sum(s >> u & 1 for u in C)
                if m == 0 or m == len(C):
                    continue
                d = sum(((s >> u) ^ (s >> v)) & 1 for u, v in edges if a[u] == a[v] == b)
                if not d:
                    beta = None
                    break
                beta = max(beta, Fraction(m*(len(C)-m), len(C)*d))
            if beta is None:
                break
        if beta is None:
            continue
        for r in parts:
            cut = sum(r[u] != r[v] for u, v in edges)
            ext = sum(r[u] != r[v] for u, v in cross)
            disagree = sum(Fraction(sum(r[u] != r[v] for u in C for v in C), len(C))
                           for C in ports.values())
            assert disagree <= 2*beta*(cut-ext)
            assert 2*ext + disagree <= 2*(1+beta)*cut
            checked += 1
    return checked


def bottleneck():
    """A dyadic witness with 49 phi < 1. Check the return and energy
    argument with exact integer numerators on two joined cubic ladders."""
    k = 64
    rows = {i: set() for i in range(2*k)}
    for base in (0, k):
        h = k//2
        for v in range(k):
            u = base + v
            rows[u] = {base + v//h*h + (v+1) % h, base + v//h*h + (v-1) % h,
                       base + (v+h) % k}
    for a, b in ((0, h), (h, 0)):
        rows[a].remove(b)
        rows[b+k].remove(a+k)
        rows[a].add(b+k)
        rows[b+k].add(a)
    assert all(len(row) == 3 and all(i in rows[j] for j in row) for i, row in rows.items())
    phi = Fraction(2, 3*k)
    assert 49*phi < 1
    T = 512  # log(64) <= T*phi <= 2*log(64)

    def advance(f):
        return [3*f[i] + sum(f[j] for j in rows[i]) for i in rows]

    f = [int(i < k) for i in rows]
    for _ in range(T):
        f = advance(f)
    assert sum(f[:k])*k >= 6**T
    seed = max(range(k), key=f.__getitem__)
    u = [int(i == seed) for i in rows]
    witness = None
    for j in range(T):
        v = advance(u)
        E, F = sum(a*a for a in u), sum(a*a for a in v)
        assert F <= 36*E
        if witness is None and 36*E-F <= 5*phi*36*E:
            witness = j, u
        u = v
    assert sum(u[:k]) == f[seed] and 6**(2*T) <= k**5*sum(a*a for a in u)
    j, f = witness
    g = [max(0, 4*k**5*a-6**j) for a in f]
    W = sum(a*a for a in g)
    assert 2*W >= (4*k**5)**2*sum(a*a for a in f)
    variation = sum(abs(g[x]**2-g[y]**2) for x in rows for y in rows[x])
    lower, coarea, best = 0, 0, 1
    for height in sorted({a*a for a in g if a}):
        S = {x for x in rows if g[x]**2 >= height}
        b = sum(len(rows[x]-S) for x in S)
        best = min(best, Fraction(b, 3*len(S)))
        coarea += 2*b*(height-lower)
        lower = height
    assert coarea == variation and best**2 <= 49*phi
    return seed, j, best



if __name__ == "__main__":
    print("Common refinements:", pairs())
    for degree in (1, 2, 3, 4, 5):
        n = degree + 1
        _, L, C, Z = hierarchy(n, list(combinations(range(n), 2)))
        assert C == Z == 0 and abs(L-log(n)) < 1e-12
    print("Bottleneck seed, time and conductance:", bottleneck())
    print("Subcubic sweep checks:", small())
    print("Port comparisons:", port_check())
    # A connected cubic bipartite prism. Size 132 exceeds the first cap 128.
    h = 66
    prism = [(v+h*i, (v+1) % h+h*i) for i in range(2) for v in range(h)]
    prism += [(v, v+h) for v in range(h)]
    for m in (1, 2):
        edges = [(u+2*h*i, v+2*h*i) for i in range(m) for u, v in prism]
        for port in (False, True):
            layers, value, C, Z = hierarchy(2*h*m, edges, port)
            if not port:
                assert Z <= 84672*log(3)
            print("n =", 2*h*m, "port =", port, "classes by level =",
                  [len(set(a.values())) for a in layers], "cost =", round(value, 6),
                  "C =", C, "Z =", Z)
