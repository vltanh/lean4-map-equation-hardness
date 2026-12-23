"""Independent consistency tests. Python 3.10+, standard library only.

The graph smoke tests use small wiring parameters. They test identities,
not asymptotic separation. None of this program is trusted by Lean.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import isclose, log
from random import Random


def packing(n, edges):
    nbr = [set() for _ in range(n)]
    for u, v in edges:
        nbr[u].add(v)
        nbr[v].add(u)
    paths = {(1 << v) | (1 << a) | (1 << b)
             for v in range(n) for a, b in combinations(nbr[v], 2)}

    @cache
    def best(mask):
        if mask.bit_count() < 3:
            return 0
        i = mask & -mask
        ans = best(mask ^ i)
        for p in paths:
            if p & i and p & mask == p:
                ans = max(ans, 1 + best(mask ^ p))
                if ans == mask.bit_count() // 3:
                    break
        return ans
    return best((1 << n) - 1)


def subdivisions():
    tests = 0
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1, 1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if (mask >> i) & 1]
            if max(Counter(x for e in edges for x in e).values()) > 3:
                continue
            old = packing(n, edges)
            for j, (u, v) in enumerate(edges):
                lifted = edges[:j] + edges[j + 1:] + [
                    (u, n), (n, n + 1), (n + 1, n + 2), (n + 2, v)]
                assert packing(n + 3, lifted) == old + 1, (edges, (u, v))
                tests += 1
    print(f"Verified {tests} edge subdivisions on all labeled subcubic graphs of orders 2–6.")


def block(m, ports):
    """Use cyclic differences for the regular tournament on m rows."""
    assert m % 2 and m > ports and ports % 2 == 0
    edges, freed = [], [[], []]
    for row in range(m):
        for j in range(m - 1):
            edges.append(((row, j), (row, (j + 1) % (m - 1))))
        for d in range(1, (m + 1) // 2):
            x = row, 2 * d - 2
            y = (row + d) % m, 2 * d - 1
            if d == 1 and row % 2 == 0 and row < ports:
                freed[0].append(x)
                freed[1].append(y)
            else:
                edges.append((x, y))
    return edges, freed


def wiring():
    # A four-cycle of atoms with alternating bundle sizes 4 and 2.
    # Use all subsets of the atoms, plus random partial rows.
    rng = Random(23)
    m, ports = 13, 6
    internal, freed = block(m, ports)
    assert len(set(i for side in freed for i, _ in side)) == ports
    edges = [((u, *v), (u, *w)) for u in range(4) for v, w in internal]
    stacks = [[side[:] for side in freed] for _ in range(4)]
    mult = [4, 2, 4, 2]
    for u, k in enumerate(mult):
        v = (u + 1) % 4
        for _ in range(k // 2):
            for a, b in [(u, v), (v, u)]:
                edges.append(((a, *stacks[a][0].pop()), (b, *stacks[b][1].pop())))
    deg = Counter(v for e in edges for v in e)
    assert len(deg) == 4 * m * (m - 1) and set(deg.values()) == {3}
    assert len({frozenset(e) for e in edges}) == len(edges)
    assert all((v[2] ^ w[2]) & 1 for v, w in edges)
    graph = {v: [] for v in deg}
    for v, w in edges:
        graph[v].append(w)
        graph[w].append(v)
    todo, seen = [next(iter(deg))], set()
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(graph[v])
    assert seen == set(deg)

    def cut(S):
        return sum((v in S) != (w in S) for v, w in edges)

    for mask in range(16):
        chosen = {v for v in deg if (mask >> v[0]) & 1}
        base = cut(chosen)
        assert base == sum(k for u, k in enumerate(mult)
                           if ((mask >> u) ^ (mask >> ((u + 1) % 4))) & 1)
        for _ in range(64):
            mod = chosen.copy()
            damage = rng.sample(range(4 * m), rng.randint(1, 8))
            for r in damage:
                u, i = divmod(r, m)
                for j in rng.sample(range(m - 1), rng.randint(1, m - 2)):
                    mod.symmetric_difference_update({(u, i, j)})
            assert cut(mod) >= base + len(damage)
            assert abs(len(mod) - len(chosen)) <= len(damage) * (m - 1)
    print("Verified cubic bipartite wiring, all 16 whole cuts and 1024 split-row cuts.")


def entropy(xs):
    return -sum(x * log(x) for x in xs if x)


def scores():
    # Direct codebooks versus the scaled formula, including zero flow.
    rng = Random(24)
    n, B, a = 64, 12, 36
    N = n * B
    edges = [(i, (i + 1) % N) for i in range(N)] + [
        (i, i + N // 2) for i in range(N // 2)]
    for _ in range(80):
        k = rng.randint(1, 18)
        module = [rng.randrange(k) for _ in range(N)]
        sizes = Counter(module)
        cuts = Counter()
        for u, v in edges:
            if module[u] != module[v]:
                cuts.update([module[u], module[v]])
        for tau in (0, 0.15, 0.9):
            p = {i: s / N for i, s in sizes.items()}
            r = {i: (1 - tau) * cuts[i] / (3 * sizes[i]) + tau * (1 - p[i]) for i in p}
            c = {i: r[i] * p[i] for i in p}
            q = sum(c.values())
            direct = q * entropy([ci / q for ci in c.values()]) if q else 0
            scaled = log(B) + (q * log(n * q) if q else 0)
            for i, s in sizes.items():
                v = p[i] + c[i]
                direct += v * entropy([c[i] / v] + [1 / (N * v)] * s)
                x = s / B
                assert isclose(cuts[i] / (a * x), cuts[i] / (3 * s))
                h = (1 + r[i]) * log(1 + r[i]) - (2 * r[i] * log(r[i]) if r[i] else 0)
                scaled += p[i] * ((1 - r[i]) * log(x) + h)
            assert isclose(direct, scaled, abs_tol=1e-11, rel_tol=0)
    print("Verified 240 direct entropy comparisons, including teleportation.")


if __name__ == "__main__":
    subdivisions()
    wiring()
    scores()
