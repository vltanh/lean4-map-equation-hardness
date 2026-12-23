"""Check centroid certificates directly on the book tree for each small graph."""
from collections import Counter, defaultdict
from math import log, isclose
from hierarchy import graphs, trees


def certificate(n, edges, tree):
    total = 2*len(edges)
    degree = Counter(v for e in edges for v in e)
    parent = {v: b for b, children in tree for v in children}
    books = dict(tree)
    root = (1 << n)-1
    adj = defaultdict(set)
    for v, p in parent.items():
        adj[v].add(p)
        adj[p].add(v)
    adj = dict(adj)
    boundary = {v: sum(bool(x & v) != bool(y & v) for x, y in edges) for v in adj}
    use = {b: boundary[b]+sum(boundary[v] for v in children)
           for b, children in tree}
    directed = edges + [(y, x) for x, y in edges]
    flows = Counter()
    budgets = Counter()
    loads = Counter()
    volume = {}
    pivot = {}

    def decompose(piece):
        points = piece & degree.keys()
        if len(points) < 2:
            return
        s = sum(degree[x] for x in points)
        for b in sorted(piece & books.keys()):
            branches = []
            for v in adj[b] & piece:
                branch, todo = {v}, [v]
                while todo:
                    add = (adj[todo.pop()] & piece) - branch - {b}
                    branch.update(add)
                    todo.extend(add)
                branch_points = branch & points
                if branch_points:
                    branches.append((branch, branch_points))
            if all(len(xs) == 1 or 2*sum(degree[x] for x in xs) <= s for _, xs in branches):
                break
        else:
            raise AssertionError("missing book centroid")
        assert len(branches) >= 2
        volume[b] = s
        budgets[s.bit_length()-1] += s
        for part, xs in branches:
            for x, y in directed:
                if x in xs and y in points - xs:
                    pivot[x, y] = b
                    loads[b] += 1
            decompose(part)

    decompose(set(adj))
    assert max(budgets.values()) <= total
    assert len(pivot) == total
    cost = s_cost = mean_k = 0
    for x, y in directed:
        p = pivot[x, y]
        b = parent[x]
        path = []
        while not (b & y):
            path.append((b, b))
            b = parent[b]
        while True:
            child, = (v for v in books[b] if v & y)
            path.append((b, child))
            if child == y:
                break
            b = child
        suffix = False
        suffix_cost = 0
        for b, symbol in path:
            flows[b] += 1
            suffix |= b == p
            ell = log(use[b]/boundary[symbol])
            cost += ell
            if suffix:
                suffix_cost += ell
        assert suffix and suffix_cost + 1e-11 >= log(use[p]/degree[y])
        assert loads[p] <= use[p]
        s_cost += log(volume[p]/degree[y])
        mean_k += volume[p].bit_length()-1
    assert flows == use
    direct = sum(t*log(use[b]/t) for b, children in tree
                 for v in (b,)+children if (t := boundary[v]))
    assert isclose(cost, direct)
    assert (s_cost-cost)/total <= 2*log(mean_k/total+2)+1e-10


if __name__ == "__main__":
    num = 0
    for n in range(2, 6):
        for edges in graphs(n):
            for tree in trees((1 << n)-1):
                certificate(n, edges, tree)
                num += 1
        print(n, num, "cumulative certificates", flush=True)
