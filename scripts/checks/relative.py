"""Independent small checks for the relative gap. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, log
from random import Random


def source():
    for a in product(range(2), repeat=4):
        best = max(sum((a[i] == b[j]) == (i == j) for i in range(4) for j in range(4))
                   for b in product(range(2), repeat=4))
        assert best == 12 - 2 * (sum(a) % 2)
    x = F(569562, 10**6) * F(31415926, 10**7) / 2
    assert sum((-1)**k * x**(2*k+1) / factorial(2*k+1) for k in range(6)) > F(39, 50)
    assert (13 - F(569562, 10**6)) / (13 - F(39, 50)) > F(101722078, 10**8)
    print("16 parity inputs and rational factor checks passed")


def margins():
    # Work in bits and use exact rationals, including the integer threshold
    # after degree reduction. The largest logarithm may be enormous.
    for j in range(1, 61):
        r = F(101, 100) - F(1, 100 * j)
        eps = (101 - 100*r) / (256*(1+r))
        y = (7 - (F(3, 4) - 4*eps))/8 + eps/2
        z = (7 - (F(11, 16) + 4*eps))/8 - eps/2
        assert (y, z) == (F(100, 128) + eps, F(101, 128) - eps)
        assert z - r*y == (101 - 100*r)/256 > 0
        for d in (3, 4, 7, 101):
            alpha = F(1, 200*d)
            beta = alpha * (z - r*y) / (2*r)
            for frac in (F(0), F(99, 100)):
                h = 1000 // beta + frac
                yes = (alpha*y + beta)*h + 5
                no = alpha*z*h - 20
                assert r*yes < no
                threshold = ((alpha*(y+z) + beta) * (h // 1)) // 2
                assert yes < threshold < no
    print("480 exact checks of factor margins and integer thresholds passed")


def four_boards():
    # Profiles scaled by 2. Endpoints' decoded probabilities are scaled by 8.
    profiles = set()
    for a, b, c, d in product(range(2), repeat=4):
        profiles.add((a+b, c+d, 2-a-c, 2-b-d))
    def dot(u, v):
        return sum(i*j for i, j in zip(u, v))
    def cross(u, v, sign):
        return dot(u, v[2:]+v[:]) if sign else dot(u, v)
    count = 0
    for x, y, z, w in product(profiles, repeat=4):
        p, t = sum(x[:2]+y[:2]), sum(z[:2]+w[:2])
        for b in range(2):
            score = dot(x, y)+dot(z, w)+cross(x, w, b)+cross(z, y, b)
            sat = p*t+(8-p)*(8-t)
            assert 4*score <= 64 + (64-sat if b else sat)
            count += 1
    print(f"{count:,} distinct signed profile quadruples passed")


def incidence_walk():
    # Two unequal degrees, a parallel pair, both signs, and independent clones.
    edges = [(0, 1, 1), (0, 1, 0), (1, 2, 1), (2, 0, 0), (1, 3, 1)]
    q, clones = 2, 2
    inc = defaultdict(list)
    for j, (u, v, _) in enumerate(edges):
        inc[u].append(j)
        inc[v].append(j)
    points = [(v, e, i, j, k) for v in inc for e in inc[v]
              for i, j, k in product(range(q), range(q), range(clones))]
    def line(v, a, s):
        return [p for p in points if p[0] == v and p[2+a] == s]
    # Enumerate all eight line tests with equal weights.
    ideal = Counter()
    for u, v, b in edges:
        for l, r, sign in [(u, u, 0), (v, v, 0), (u, v, b), (v, u, b)]:
            for a, s in product(range(2), range(q)):
                left, right = line(l, a, s), line(r, a ^ sign, s)
                weight = F(1, len(edges)*8*q*len(left)*len(right))
                for x, y in product(left, right):
                    ideal[x, y] += weight
    # Compute the incidence sandwich independently, entry by entry.
    walk = Counter()
    for x in points:
        v = x[0]
        for a, move in product(range(2), repeat=2):
            for e in inc[v]:
                u, w, b = edges[e]
                target = (w if u == v else u) if move else v
                right = line(target, a ^ (move*b), x[2+a])
                for y in right:
                    walk[x, y] += F(1, len(points)*4*len(inc[v])*len(right))
    assert walk == ideal and sum(walk.values()) == 1
    for side in (0, 1):
        for x in points:
            assert sum(w for e, w in walk.items() if e[side] == x) == F(1, len(points))
    for bits in product(range(2), repeat=len(inc)):
        t = F(sum(bits[u] ^ bits[v] == b for u, v, b in edges), len(edges))
        same = sum(w for (x, y), w in walk.items() if x[2+bits[x[0]]] == y[2+bits[y[0]]])
        lower = (1+t)/4
        assert same == lower + (1-lower)/q
    print(f"Two identical {len(points)} x {len(points)} rational kernels and all 16 assignments passed")


def arbitrary_labels():
    rng = Random(745)
    for q, d in [(2, 3), (4, 1), (11, 2), (19, 5)]:
        for _ in range(100):
            n = rng.randrange(2, 2*q*q*d+1)
            boards = []
            for _ in range(2):
                cells = [(i, j, rng.randrange(n)) for i, j, k in
                         product(range(q), range(q), range(d))]
                freq = [Counter((p[a], p[2]) for p in cells) for a in range(2)]
                own = [Counter(), Counter()]
                for i, j, s in cells:
                    a = int(freq[0][i, s] < freq[1][j, s])
                    own[a][(i, j)[a], s] += 1
                pop = Counter(s for i, j, s in cells)
                for a in range(2):
                    for key, cnt in freq[a].items():
                        assert (cnt - own[a][key])**2 <= pop[key[1]] * d
                boards.append((freq, own, pop))
            x, y = boards
            pop = x[2]+y[2]
            for a, b in product(range(2), repeat=2):
                i = rng.randrange(q)
                def credited(z, axis):
                    return sum(c for (j, _), c in z[1][axis].items() if i == j) / (q*d)
                value = sum(log(2*q*q*d/c)*x[0][a][i,s]*y[0][b][i,s]
                            for s, c in pop.items()) / (q*d)**2
                assert value <= log(q)*credited(x, a)*credited(y, b)+log(2*d)+5
    print("400 pairs of random labelled boards, including split cells, passed")


def short_cycles(blocks):
    # A block is a list of neighbour lists on its left side, with no
    # parallel edges or four-cycles within one block.
    left = defaultdict(list)
    right = defaultdict(list)
    for b, rows in enumerate(blocks):
        for x, row in enumerate(rows):
            for y in row:
                left[x].append((y, b))
                right[y].append((x, b))
    two = [(x, b) for x in left for (y, b), (z, _) in combinations(left[x], 2) if y == z]
    if two:
        return 2, two, left, right
    paths = defaultdict(list)
    for x, row in left.items():
        for (y, b), (z, c) in combinations(row, 2):
            paths[tuple(sorted([y, z]))].append((x, b, c))
    four = []
    for group in paths.values():
        for (x, b, c), (y, d, e) in combinations(group, 2):
            if b != c:
                four.append((x, b))
            elif d != e:
                four.append((y, d))
            else:
                # Both changes of block are on the right.
                four.append((x, None))
    return 4, four, left, right


def switches():
    # Several disjoint chunks allow a distant transposition partner.
    # Each chunk starts as one cycle plus a matching.
    k, chunk = 1024, 32
    def shift(i, d):
        return i//chunk*chunk + (i+d) % chunk
    blocks = [[[i, shift(i, 1)] for i in range(k)],
              [[shift(i, 0 if i < chunk else 2 if i < 2*chunk else 5)] for i in range(k)]]
    steps = Counter()
    previous = None
    while True:
        ell, bad, left, right = short_cycles(blocks)
        if previous:
            old, num = previous
            assert ell > old or (ell == old and len(bad) < num)
        if not bad:
            break
        steps[ell] += 1
        previous = ell, len(bad)
        x, b = next(pair for pair in bad if pair[1] is not None)
        near = {x}
        for _ in range(7):
            near |= {z for i in near for y, _ in left[i] for z, _ in right[y]}
        y = next(i for i in range(k-1, -1, -1) if i not in near)
        rows = blocks[b]
        rows[x], rows[y] = rows[y], rows[x]
    assert steps[2] and steps[4]
    print(f"Strict descent on every switch through parallel pairs and squares: {dict(steps)}")


if __name__ == "__main__":
    source()
    margins()
    four_boards()
    incidence_walk()
    arbitrary_labels()
    switches()
