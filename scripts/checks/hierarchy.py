"""Exhaustive small checks for the hierarchical paper. Standard library only."""
from functools import cache
from itertools import combinations, product
from math import exp, log, sqrt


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
        mean_depth = sum(vol[s] for s in d)/total
        depth = max(sum(bool(s & (1 << i)) for s in d) for i in range(n))
        sharp = 0.
        for _ in range(1, depth):
            sharp += exp(-1-sharp)
        assert structural - direct <= min(log(mean_depth), sharp) + eps
        assert direct - structural <= 2*log(2)*(mean_depth-1) + eps
        trial = sum(2*out[s]+d[s] for s in d if s != root)/total
        assert direct <= structural + log(2)*trial + eps
        penalty = 2*log(2)*sum(out[s] for s in d)/total
        assert structural + log(gamma) - 1 <= direct + eps
        assert direct <= structural + log(2) + penalty + eps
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
            assert expected <= structural + b + log(2) + eps


def ladder_extrema():
    """Evaluate both mixed ladder codes using symbol counts at fixed height."""
    for height in range(1, 9):
        b = [0.]
        for _ in range(1, height):
            b.append(b[-1] + exp(-1-b[-1]))
        for rungs in (256, 8192):
            n = 2*rungs
            edges = [(i, rungs+i) for i in range(rungs)]
            edges += [(offset+i, offset+(i+1) % rungs)
                      for offset in (0, rungs) for i in range(rungs)]
            total = 2*len(edges)

            def costs(books):
                # Process children before parents. A book is a vertex set
                # together with indices of its immediate child books.
                boundary, direct, structural = [], 0., 0.
                for block, children in books:
                    size = len(block)
                    named = size - sum(len(books[j][0]) for j in children)
                    exits = sum((u in block) != (v in block) for u, v in edges)
                    boundary.append(exits)
                    rates = [exits] + [boundary[j] for j in children] + [3]*named
                    weight = sum(rates)
                    direct += sum(r*log(weight/r) for r in rates if r)
                    structural += 3*named*log(size)
                    structural += sum(boundary[j]*log(size/len(books[j][0]))
                                      for j in children)
                return direct/total, structural/total

            batch = [0]
            for v in reversed(b[:-1]):
                step = round((rungs-batch[-1])*exp(-1-v))
                assert 0 < step < rungs-batch[-1]
                batch.append(batch[-1]+step)
            books = []
            for start in reversed(batch):
                suffix = {v for v in range(n) if v % rungs >= start}
                books.append((suffix, [len(books)-1] if books else []))
            L, S = costs(books)
            assert -1e-10 <= b[-1]-(S-L) <= 4*height*log(n)/n

            books, roots = [], []
            for side in (0, 1):
                color = [v for v in range(n) if (v+v//rungs) % 2 == side]
                children = []
                for start in reversed(range(height-1)):
                    books.append((set(color[start:]), children))
                    children = [len(books)-1]
                roots += children
            books.append((set(range(n)), roots))
            L, S = costs(books)
            loss = 2*log(2)*(height-1)*(height-2)/n
            assert abs((L-S)+loss-2*log(2)*(height-1)) < 1e-9


if __name__ == '__main__':
    ladder_extrema()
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
