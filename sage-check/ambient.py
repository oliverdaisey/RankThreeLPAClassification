"""Optional independent audit. Run sage -python sage-check/ambient.py.

Enumerate actual rational functions over QQ. No proposed neighbours, leading
terms, period tests, or saved lists of states are used to identify clusters.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from time import monotonic
import json

from sage.all import QQ, PolynomialRing, version

DATA = Path(__file__).resolve().parent.parent / "proof"
R = PolynomialRing(QQ, "x,y,z")
X = R.gens()
K = R.fraction_field()
I = range(3)


def monic(f):
    return R(f * (1 / f.lc()))


def replace(F, i, value):
    return F(*(value if i == j else x for j, x in enumerate(X)))


@lru_cache(None)
def order(f, g, j):
    # Use x_j in place of the inverse of the fresh variable in (2.1).
    a = replace(f, j, X[j] * g)
    assert a and g.degree() > 0
    m = 0
    while True:
        a, r = a.quo_rem(g)
        if r:
            return m
        m += 1


def row_update(f, i, Z, scale):
    # The new variable is the raw partner divided by scale.
    if not f.degree(X[i]):
        return f
    g = K(replace(f, i, Z / (scale * X[i]))).numerator()
    # Saturate by the coordinate variables and the numerator of Z.
    h = Z.numerator() * X[0] * X[1] * X[2]
    while True:
        d = g.gcd(h)
        if d.degree() == 0:
            return monic(g)
        g, r = g.quo_rem(d)
        assert g and not r


def common_monomial(f):
    powers = f.exponents()
    return (
        X[0] ** min(p[0] for p in powers)
        * X[1] ** min(p[1] for p in powers)
        * X[2] ** min(p[2] for p in powers)
    )


def raw_partner(U, f, i, m):
    # Evaluate f at the three fractions with a single common denominator.
    d = f.degrees()
    A, B = zip(*U)
    p = R.zero()
    for t, c in f.dict().items():
        z = R(c)
        for j in I:
            z *= A[j] ** t[j] * B[j] ** (d[j] - t[j])
        p += z
    p *= B[i]
    q = A[i]
    for j in I:
        p *= B[j] ** m[j]
        q *= A[j] ** m[j] * B[j] ** d[j]
    # A Laurent function has only a monomial denominator after reduction.
    # Perform the exact division, then check the full polynomial identity.
    b = common_monomial(q)
    a, rem = p.quo_rem(q // b)
    assert a and not rem
    h = common_monomial(a).gcd(b)
    a, b = a // h, b // h
    scale = a.lc()
    a = monic(a)
    assert scale * a * q == p * b
    assert common_monomial(a).gcd(b) == 1 and b.lc() == 1
    return (a, b), scale


def mutate(U, F, i):
    m = tuple(0 if i == j else order(F[i], F[j], j) for j in I)
    V = list(U)
    V[i], scale = raw_partner(U, F[i], i, m)
    G = list(F)
    for j in I:
        if j == i or not F[j].degree(X[i]):
            continue
        k = 3 - i - j
        assert not m[j]
        Z = K(replace(F[i], j, 0)) / X[k] ** m[k]
        G[j] = row_update(F[j], i, Z, scale)
    return tuple(V), tuple(G)


# Optional changes of initial chart keep expanded polynomials small. These
# short words were selected using predicted coordinate widths. ANY choices
# give mutation-equivalent seeds, irrespective of prediction.
STARTS = {
    3: "0210",
    65: "210",
    88: "012",
    109: "012",
    135: "012",
    143: "012",
    149: "120",
    150: "120",
    155: "120",
    156: "120",
    157: "120",
    166: "120",
    168: "120",
    171: "12021",
    201: "210",
    207: "01212",
    221: "12120",
    272: "12",
    280: "12",
    308: "1202",
    339: "012",
    340: "012",
    342: "0210",
    359: "12",
    376: "012",
    394: "1020",
    396: "2102",
    407: "21",
    412: "210",
    413: "120",
    416: "12",
    417: "210",
    419: "012",
    421: "120",
    423: "12",
    428: "12",
    429: "210",
    434: "120",
    437: "120",
    439: "12021",
    440: "12",
    441: "10",
    482: "1021",
    489: "102",
    492: "10201",
    504: "102",
    505: "102",
    510: "01201",
    514: "0210",
    519: "12",
    520: "210",
    529: "020",
    545: "102012",
}


stats = Counter()


def hull(points):
    # Exact planar convex hull via the lower and upper chains.
    def half(sequence):
        chain = []
        for x, y in sequence:
            while len(chain) >= 2:
                (p, q), (r, s) = chain[-2:]
                if (r - p) * (y - s) > (s - q) * (x - r):
                    break
                chain.pop()
            chain.append((x, y))
        return chain

    a = sorted(set(points))
    return set(half(a)) | set(half(reversed(a)))


@lru_cache(None)
def support(f):
    return tuple(tuple(map(int, t)) for t in f.exponents())


def check_polygons(f, g, i):
    for j in I:
        if i == j or not f[j].degree(X[i]):
            assert f[j] == g[j]
            continue
        k = 3 - i - j
        a = [t[k] - order(f[i], f[k], k) for t in support(f[i]) if t[j] == 0]
        l, u = min(a), max(a)
        D = int(f[j].degree(X[i]))
        old = [(t[i], t[k] + w * t[i]) for t in support(f[j]) for w in (l, u)]
        L = min(y for x, y in old)
        H = int(g[j].degree(X[k]))
        C = max(y for x, y in old) - L - H
        assert C >= 0 and (l != u or C == 0)
        if not f[i].degree(X[j]):
            assert C == order(f[j], f[i], i) * (u - l)
        rebuilt = [(D - t[i], t[k] + L + r) for t in support(g[j]) for r in (0, C)]
        assert hull(old) == hull(rebuilt)
        stats["dependent row updates"] += 1
        stats["positive cancellation"] += int(C > 0)
        stats["missing support columns"] += int(
            len({t[i] for t in support(f[j])}) < D + 1
        )


def det(a, b, c):
    return sum(a[i] * (b[i - 2] * c[i - 1] - b[i - 1] * c[i - 2]) for i in I)


def leading(pair):
    # Read the lexicographic exponent from the actual expanded fraction.
    p, q = pair
    return tuple(x - y for x, y in zip(max(support(p)), max(support(q))))


def check_links(T, queue, edges, names):
    rays = {i: leading(q) for q, i in names.items()}
    assert len(rays) == len(set(rays.values()))
    links = defaultdict(lambda: defaultdict(set))
    strong = True
    for t, tri in enumerate(T):
        u, f = queue[t]
        assert abs(det(*(rays[a] for a in tri))) == 1
        strong &= all(any(g.degree(x) > 0 for g in f) for x in X)
        for i in I:
            a, b, c = tri[i], tri[i - 2], tri[i - 1]
            links[a][b].add(c)
            links[a][c].add(b)
            s, r = edges[t, i]
            p = max(
                support(f[i]),
                key=lambda t: tuple(sum(t[j] * rays[tri[j]][k] for j in I) for k in I),
            )
            coeff = [-1 if i == j else p[j] - order(f[i], f[j], j) for j in I]
            predicted = tuple(sum(coeff[j] * rays[tri[j]][k] for j in I) for k in I)
            assert predicted == rays[T[s][r]]
    if not strong:
        high = {a for a, L in links.items() if len(L) >= 5}
        assert len(high) == 2 and all(high.intersection(t) for t in T)
        stats["weak cases"] += 1
    for a, L in links.items():
        assert all(len(x) == 2 for x in L.values())
        b = min(L)
        path = [b, next(t for t in L[b] if det(rays[a], rays[b], rays[t]) > 0)]
        while True:
            (c,) = L[path[-1]] - {path[-2]}
            if c == b:
                break
            assert c not in path
            path.append(c)
        assert len(path) == len(L)
        # Orient the quotient by rays[a]. Check each sector, then count
        # crossings of an auxiliary ray not parallel to any boundary ray.
        normal = rays[a]
        v = [rays[t] for t in path]
        assert all(det(normal, v[i - 1], w) == 1 for i, w in enumerate(v))
        d = next(
            (1, n, n * n)
            for n in range(2 * len(v) + 1)
            if all(det(normal, w, (1, n, n * n)) for w in v)
        )
        assert (
            sum(
                det(normal, v[i - 1], d) > 0 and det(normal, d, w) > 0
                for i, w in enumerate(v)
            )
            == 1
        )
        stats["links"] += 1
        stats["octagons"] += int(len(L) == 8)

    # Walk on the actual ordered triangles. Compare positions, with no
    # identification of triangles or slots by a symmetry of their data.
    def swap(C, k):
        t, p = C
        q = list(p)
        q[k - 1], q[k - 2] = p[k - 2], p[k - 1]
        return t, tuple(q)

    def cross(C, i):
        t, p = C
        s, r = edges[t, p[i]]
        return s, tuple(r if j == i else T[s].index(T[t][p[j]]) for j in I)

    def follow(C, k):
        return swap(cross(C, (k + 1) % 3), k)

    words = {}
    for t, tri in enumerate(T):
        f = queue[t][1]
        for p in permutations(I):
            for k in I:
                i, j = p[k - 2], p[k - 1]
                product = int(f[i].degree(X[j]) * f[j].degree(X[i]))
                n = 3 if f[i] == f[j] else {0: 4, 1: 5, 2: 6, 3: 8}[product]
                assert n == len(links[tri[p[k]]])
                start = (t, p)
                C = start
                word = []
                ordinary = start
                for r in range(n):
                    word.append(C)
                    C = follow(C, k)
                    ordinary = cross(ordinary, (k + 1 + r % 2) % 3)
                assert len({s for s, q in word}) == n and C == start
                assert ordinary == (swap(start, k) if n % 2 else start)
                words[start, k] = word
    for (C, k), word in words.items():
        for step in (-1, 1):
            neighbour = cross(C, (k + step) % 3)
            assert words[neighbour, k] == [
                swap(word[(step - r) % len(word)], k) for r in range(len(word))
            ]
            stats["word reversals"] += 1


def explore(rows, name):
    F = tuple(
        monic(sum(c * X[i - 2] ** a * X[i - 1] ** b for a, b, c in row))
        for i, row in enumerate(rows)
    )
    U = tuple((x, R.one()) for x in X)
    for i in map(int, STARTS.get(name, "")):
        # Re-express the new seed in independent coordinates at each step.
        # Every such re-expression is a field isomorphism.
        _, F = mutate(U, F, i)
    queue = [(U, F)]
    seen = {frozenset(U): 0}
    edges = {}
    for t, (u, f) in enumerate(queue):
        for i in I:
            v, g = mutate(u, f, i)
            check_polygons(f, g, i)
            key = frozenset(v)
            assert len(key) == 3 and v[i] not in u
            if key not in seen:
                assert len(queue) < 300, "Unexpectedly large class"
                seen[key] = len(queue)
                queue.append((v, g))
            s = seen[key]
            w, h = queue[s]
            p = tuple(w.index(a) for a in v)
            for j in I:
                assert monic(g[j](*(X[k] for k in p))) == h[p[j]]
            edges[t, i] = (s, p[i])
    assert all(edges[e] == z for z, e in edges.items())
    names = {}
    T = [tuple(names.setdefault(x, len(names)) for x in u) for u, f in queue]
    assert set(
        Counter(frozenset(l) for t in T for l in combinations(t, 2)).values()
    ) == {2}
    check_links(T, queue, edges, names)
    return T


def fingerprint(T):
    # A rooted triangle and its ordered vertices force all adjacent triangles.
    # Use full lists of triples of discovery numbers, without a graph library.
    valence = Counter(x for t in T for x in t)
    adj = defaultdict(set)
    for t in T:
        for x in t:
            adj[frozenset(t) - {x}].add(x)
    assert all(len(opposite) == 2 for opposite in adj.values())

    def rooted(t):
        order = list(t)
        number = dict(zip(t, I))
        todo = [t]
        visited = {frozenset(t)}
        output = []
        for u in todo:
            output.append(tuple(number[x] for x in u))
            for x in u:
                side = frozenset(u) - {x}
                (y,) = adj[side] - {x}
                if side | {y} in visited:
                    continue
                visited.add(side | {y})
                if y not in number:
                    number[y] = len(order)
                    order.append(y)
                todo.append(tuple(y if z == x else z for z in u))
        assert len(todo) == len(T)
        return tuple(output)

    # Restrict roots using the intrinsic multiset of valences.

    least = min(tuple(sorted(valence[x] for x in t)) for t in T)
    return min(
        rooted(t)
        for q in T
        for t in permutations(q)
        if tuple(valence[x] for x in t) == least
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    start = monotonic()
    print(version(), flush=True)
    actual = {}
    sizes = Counter()
    for row in (DATA / "seeds.jsonl").read_text().splitlines():
        name, _, rows = json.loads(row)
        assert name not in actual
        T = explore(rows, name)
        actual[name] = fingerprint(T)
        sizes[name] = len(T)
        if len(actual) % 100 == 0 or name in (171, 439, 545):
            print(
                len(actual),
                "seeds, last",
                name,
                "size",
                len(T),
                "seconds %.1f" % (monotonic() - start),
                flush=True,
            )
    # Compare with the catalogue only after the direct computations finish.
    catalogue = json.loads((DATA / "catalogue.json").read_text())
    expected = {}
    for poly in catalogue:
        if poly["region"] == "constant":
            continue
        key = fingerprint(poly["clusters"])
        for w in poly["witnesses"]:
            assert w["case"] not in expected
            expected[w["case"]] = key
    assert actual == expected
    n, count = sum(sizes.values()), len(set(actual.values()))
    print(
        "Direct enumeration over QQ:",
        len(actual),
        "seeds,",
        n,
        "clusters,",
        3 * n,
        "directed mutations,",
        count,
        "types.",
    )
    print("Cases above 72:", sorted((a, b) for a, b in sizes.items() if b > 72))
    assert (len(actual), n, count) == (567, 17198, 251)
    print("Local checks", sorted(stats.items()))
    assert stats["word reversals"] == n * 36 and stats["links"] == n // 2 + 2 * len(
        actual
    )
    print("All ambient cluster incidences agree with the catalogue.")
    print("Elapsed %.1fs" % (monotonic() - start))


if __name__ == "__main__":
    main()
