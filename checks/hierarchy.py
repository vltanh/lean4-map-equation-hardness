"""Exhaustive small checks for the hierarchical paper. Standard library only."""
from functools import cache
from itertools import combinations, product
from math import log, sqrt


def splits(s):
    """Unordered set partitions, with the first block containing the lowest bit."""
    if not s:
        yield ()
        return
    smallest = s & -s
    rest = s ^ smallest
    a = rest
    while True:
        for tail in splits(rest ^ a):
            yield (a | smallest,) + tail
        if not a:
            break
        a = (a - 1) & rest


@cache
def trees(s):
    """Every reduced laminar tree on the labelled leaves of s, including mixed books."""
    if not s & (s-1):
        return ((),)
    result = []
    for children in splits(s):
        if len(children) < 2:
            continue
        for subtrees in product(*(trees(c) for c in children)):
            result.append(sum(subtrees, ()) + ((s, children),))
    return tuple(result)


def graphs(n):
    potential = list(combinations([1 << i for i in range(n)], 2))
    for bits in range(1 << len(potential)):
        edges = [(x, y) for i, (x, y) in enumerate(potential) if bits >> i & 1]
        seen = 1
        for _ in range(n):
            for x, y in edges:
                if seen & (x | y):
                    seen |= x | y
        if seen == (1 << n)-1:
            yield edges


def check(n, edges, prune):
    total = 2*len(edges)
    root = (1 << n)-1
    vol, out = {}, {}
    for s in range(1, root+1):
        vol[s] = sum(int(bool(s & i)) for edge in edges for i in edge)
        out[s] = sum(bool(x & s) != bool(y & s) for x, y in edges)
    gamma = min([1.] + [out[s]*total/(vol[s]*(total-vol[s])) for s in range(1, root)])
    pi = [vol[1 << i]/total for i in range(n)]
    h = sum(-p*log(p) for p in pi)
    eps = 1e-11

    def recursive(tree):
        # Direct weighted Shannon entropies, including the exit symbol.
        value = 0.
        for s, children in tree:
            symbols = [out[s]] + [out[c] for c in children]
            w = sum(symbols)
            value += sum(u*log(w/u) for u in symbols if u)
        return value / total

    def f(x):
        return x*log(x) if x else 0.

    for tree in trees(root):
        direct = recursive(tree)
        d = dict.fromkeys((s for s, _ in tree), 0)
        for x, y in edges:
            # Subtrees precede ancestors.
            lca = next(s for s, _ in tree if x & s and y & s)
            d[lca] += 2
        assert sum(d.values()) == total
        expanded = h
        structural = h + sum(d[s]/total * log(vol[s]/total) for s in d)
        from_cuts = 0.
        for s, children in tree:
            use = out[s] + sum(out[c] for c in children)
            assert use == 2*out[s]+d[s]
            expanded += f(use/total) - 2*f(out[s]/total)
            from_cuts += sum(out[c]/total*log(vol[s]/vol[c]) for c in children)
            tail = sum(d[t] for t in d if vol[t] >= vol[s])
            assert tail <= total - vol[s] + out[s] + d[s]
            assert use + eps >= gamma * vol[s] * tail / total
        assert abs(expanded-direct) < eps
        assert abs(structural-from_cuts) < eps
        penalty = 2*log(2)*sum(out[s] for s in d)/total
        assert structural + log(gamma) - 1 <= direct + eps
        assert direct <= structural + 1 + log(2) + penalty + eps
        if len(set(pi)) == 1 and n >= 4:
            def hit(cap):
                def label(x):
                    return next((s for s in reversed(d) if s & x and vol[s]*cap <= total), x)
                return sum(label(x) == label(y) for x, y in edges)/len(edges)
            assert structural + eps >= h - log(2) - log(2)*hit(2) - h*hit(4)
        if prune:
            # Average exactly over the finitely many distinct offsets, up to roundoff.
            b = 2*sqrt(log(2)*structural)
            height = {s: log(total/vol[s]) for s in d}
            parent = {c: s for s, children in tree for c in children}
            stops = sorted({0., b} | {t % b for t in height.values()})
            expected = 0.
            for lo, hi in zip(stops, stops[1:]):
                offset = (lo+hi)/2
                keep = {root}
                for s in d:
                    if s != root and (height[s]-offset)//b > (height[parent[s]]-offset)//b:
                        keep.add(s)
                children = {s: [] for s in keep}
                for child, ancestor in parent.items():
                    if child not in keep and child & (child-1):
                        continue
                    while ancestor not in keep:
                        ancestor = parent[ancestor]
                    children[ancestor].append(child)
                expected += (hi-lo)/b * recursive(children.items())
            assert expected <= structural + b + 1 + log(2) + eps


if __name__ == '__main__':
    checks = 0
    for n in range(2, 6):
        count = 0
        for edges in graphs(n):
            check(n, edges, n < 5 or len(edges) in (4, 10))
            count += 1
        num = len(trees((1 << n)-1))
        checks += count*num
        print(f"{n} vertices, {count} connected labelled graphs, {num} reduced trees each.")
    print(f"Verified {checks:,} graph/tree pairs.")
