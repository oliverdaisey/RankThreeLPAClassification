"""Sage-only witness replay. Run sage -python sage-check/replay.py.
No enumeration output or code from the C++/Python verifier is used.
"""

import json
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
from time import monotonic

from sage.all import GF, QQ, ZZ, Graph, Polyhedron, PolynomialRing, version

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "proof"
SOURCE = "2322ff5c0fbc8f4af3eb210d63c8eb8e684b3145caf6a51754781ef2a8ec334f"
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
# Use polynomial coordinates throughout. Specifying an unused coefficient
# disables the automatic detection of symbolic parameters.
R = PolynomialRing(ZZ, names="x,y,z,u")
X, PARAM = R.gens()[:3], R.gen(3)
slots = range(3)


def load_package(path):
    assert sha256(path.read_bytes()).hexdigest() == SOURCE, "Unexpected LPASeed version"
    spec = spec_from_file_location("lp_algebra_seed", path)
    mod = module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod.LPASeed


LPASeed = load_package(HERE / "vendor" / "lp_algebra_seed.py")


def check_lines(rows, certificates, counts):
    """Lemma 8.3. Preserve total degree, then test irreducibility over GF(p)."""
    assert len(rows) == len(certificates) == 3
    for row, (p, a, b) in zip(rows, certificates):
        assert p in (2, 3, 5, 7, 11)
        t = PolynomialRing(GF(p), "t").gen()
        h = sum(c * t**i * (a * t + b) ** j for i, j, c in row)
        assert h.degree() == max(i + j for i, j, c in row) > 0 and h.is_irreducible()
        counts[p] += 1


def expression(row, i):
    terms = []
    for a, b, c in row:
        e = [0] * 3
        e[i - 2], e[i - 1] = a, b
        assert c > 0
        powers = [x if t == 1 else x + "**" + str(t) for x, t in zip("xyz", e) if t]
        if c != 1 or not powers:
            powers.insert(0, str(c))
        terms.append((e, "*".join(powers)))
    return " + ".join(t for e, t in sorted(terms, reverse=True))


def initial(rows):
    # For nonconstant rows work over ZZ after removing integer content.
    # By Proposition 4.1 and Gauss's lemma this gives the stated QQ example.
    polys = {}
    for i, row in enumerate(rows):
        content = gcd(*(c for a, b, c in row))
        assert content and all(a >= 0 and b >= 0 and c for a, b, c in row)
        assert len({(a, b) for a, b, c in row}) == len(row)
        polys[X[i]] = sum(
            (c // content) * X[i - 2] ** a * X[i - 1] ** b for a, b, c in row
        )
    S = LPASeed(polys, coefficients=(PARAM,), base_ring=ZZ)
    assert all(f.degree() > 0 for f in S.exchange_polys())
    return S


@lru_cache(None)
def hull(support):
    P = Polyhedron(vertices=list(support), base_ring=QQ)
    return tuple(sorted(tuple(map(int, p)) for p in P.vertices()))


def describe(S):
    # The order of a row's two axes is cyclic. Extract exponents from
    # LPASeed's own ordinary and Laurent polynomials.
    result = []
    for i, (f, h) in enumerate(zip(S.exchange_polys(), S.laurent_polys())):
        assert f == h.numerator() and h.denominator().is_monomial()
        (d,) = h.denominator().exponents()
        assert d[i] == d[3] == 0 and all(t[i] == t[3] == 0 for t in f.exponents())
        pts = tuple(
            sorted((int(t[(i + 1) % 3]), int(t[(i + 2) % 3])) for t in f.exponents())
        )
        assert min(a for a, b in pts) == min(b for a, b in pts) == 0
        result.append((hull(pts), int(d[(i + 1) % 3]), int(d[(i + 2) % 3])))
    return tuple(result)


def period(B, k):
    P, m, _ = B[k - 2]
    Q, _, n = B[k - 1]
    a, b = max(x for x, y in P), max(y for x, y in Q)
    if a == b == 0:
        assert m == n and m in (0, 1)
        return 3 if m else 4
    assert a * b < 4
    return (4, 5, 6, 8)[a * b]


def propose(G, B, i):
    P, m, n = B[i]
    H = list(G)
    H[i] = max(
        tuple(
            (a - m) * v + (b - n) * w - u for u, v, w in zip(G[i], G[i - 2], G[i - 1])
        )
        for a, b in P
    )
    return tuple(H)


def triangles(S):
    # The labels only propose identifications. Prove them using Lemma 8.1.
    work = [(I, S)]
    found = {frozenset(I): 0}
    records, next_at, marked = {}, {}, set()
    for u, (G, U) in enumerate(work):
        B = describe(U)
        records[u] = G, B
        for i in slots:
            H = propose(G, B, i)
            key = frozenset(H)
            assert len(key) == 3
            if key not in found:
                assert len(work) < 90, "Candidate did not close"
                found[key] = len(work)
                marked.add((u, len(work)))
                # A fresh coordinate chart avoids expanding the ambient cluster
                # variables. Only the local exchange rows are needed.
                V = U.mutate(i, inplace=False)
                W = LPASeed(
                    dict(zip(X, V.exchange_polys())),
                    coefficients=(PARAM,),
                    base_ring=ZZ,
                )
                assert W.laurent_polys() == V.laurent_polys()
                work.append((H, W))
            next_at[u, i] = (found[key], H)
    n = len(work)
    links = defaultdict(list)
    edges = set()
    for u, (G, B) in records.items():
        for i in slots:
            v, H = next_at[u, i]
            K = records[v][0]
            assert u != v and set(G) & set(K) == set(G) - {G[i]}
            assert next_at[v, K.index(H[i])][0] == u
            e = tuple(sorted((u, v)))
            edges.add(e)
            for p in set(G) & set(K):
                links[p].append(e)
    # Each unordered side has exactly two triangles, so the neighbours
    # just checked account for all edge incidences.
    sides = Counter(
        frozenset(pair) for G, _ in records.values() for pair in combinations(G, 2)
    )
    assert set(sides.values()) == {2}
    assert len(edges) * 2 == 3 * n and len(links) + n - len(edges) == 2
    faces = [set(l) for l in links.values()]
    for f in faces:
        L = Graph(list(f))
        assert L.is_connected() and L.is_regular(2) and L.size() == len(f)
    for u, (G, B) in records.items():
        for k in slots:
            assert len(links[G[k]]) == 2 * period(B, k)
    assert len(marked) == n - 1 and marked <= edges
    while marked != edges:
        for f in faces:
            if len(f - marked) == 1:
                marked.update(f)
                break
        else:
            raise AssertionError("Unproved gluing")
    return records, next_at


def is_strong(B):
    # All rows are nonconstant. In rank three it suffices that no column is empty.
    for j in slots:
        if not (any(x for x, y in B[j - 1][0]) or any(y for x, y in B[j - 2][0])):
            return False
    return True


def decorations(records, next_at):
    # Construct the three cycle words directly from the realised triangles.
    base = {}
    successors = {}
    for u, (G, B) in records.items():
        for p in permutations(slots):
            ordered = []
            for i, j in enumerate(p):
                P, m, n = B[j]
                if p[i - 2] != (j + 1) % 3:
                    P, m, n = tuple(sorted((b, a) for a, b in P)), n, m
                ordered.append((P, m, n))
                v, H = next_at[u, j]
                K = records[v][0]
                successors[u, p, i] = (v, tuple(K.index(H[t]) for t in p))
            base[u, p] = tuple(ordered)

    def word(start, k):
        u, p = start
        values = []
        for _ in range(period(base[start], k)):
            values.append(base[u, p])
            u, q = successors[u, p, (k + 1) % 3]
            p = list(q)
            p[k - 1], p[k - 2] = p[k - 2], p[k - 1]
            p = tuple(p)
        assert (u, p) == start
        return tuple(values)

    states = [tuple(word(s, k) for k in slots) for s in base]
    assert next(iter(base)) == (0, (0, 1, 2))
    return states[0], Counter(states)


def code(T):
    # Canonicalise the full bipartite vertex-facet incidence graph in Sage.
    names = {}
    E = [
        (i, names.setdefault(x, len(T) + len(names)))
        for i, t in enumerate(T)
        for x in t
    ]
    assert all(len(set(t)) == len(t) == 3 for t in T)
    partition = [list(range(len(T))), list(names.values())]
    return (
        len(T),
        len(names),
        Graph(E).canonical_label(partition=partition).graph6_string(),
    )


def convex_code(model):
    V = [[QQ(z) / d for z in (x, y, w)] for x, y, w, d in model["vertices"]]
    P = Polyhedron(vertices=V, base_ring=QQ)
    assert P.dim() == 3 and P.n_vertices() == len(V)
    M = P.incidence_matrix()
    return code([tuple(j for j, a in enumerate(row) if a) for row in M.rows()])


def main():
    print(version(), "LPASeed sha256", SOURCE, flush=True)
    start = monotonic()
    examples = list(map(json.loads, (DATA / "seeds.jsonl").read_text().splitlines()))
    certificates = list(
        map(json.loads, (DATA / "lines.jsonl").read_text().splitlines())
    )
    assert len(examples) == len(certificates)
    formulas, realised, primes = {}, {}, Counter()
    actual, strong, weak, flags = {}, set(), set(), set()
    sizes = Counter()
    for num, (case, start_flag, F) in enumerate(examples, 1):
        assert case not in actual
        name, *lines = certificates[num - 1]
        assert name == case
        check_lines(F, lines, primes)
        formulas[case] = [expression(row, i) for i, row in enumerate(F)]
        records, neighbours = triangles(initial(F))
        key = code([G for G, B in records.values()])
        actual[case] = key
        sizes[case] = len(records)
        assert isinstance(case, int) == all(is_strong(B) for G, B in records.values())
        if isinstance(case, int):
            strong.add(key)
            first, freq = decorations(records, neighbours)
            realised[case] = (start_flag, first, freq)
            assert len(set(freq.values())) == 1 and flags.isdisjoint(freq)
            flags.update(freq)
        else:
            assert start_flag is None
            weak.add(key)
        if num % 100 == 0 or case in (171, 439, 545):
            print(
                num,
                "examples, last",
                case,
                "clusters",
                len(records),
                "elapsed %.1fs" % (monotonic() - start),
                flush=True,
            )
    print("Irreducibility certificates", sorted(primes.items()))
    assert primes == {2: 726, 3: 530, 5: 367, 7: 73, 11: 5}
    assert {k: v for k, v in sizes.items() if v > 72} == {171: 86, 439: 90, 545: 90}
    assert len(actual) == 567 and sum(sizes.values()) == 17198
    assert sum(isinstance(k, int) for k in actual) == 559 and len(flags) == 67708
    assert len(strong) == 245 and len(weak) == 6 and strong.isdisjoint(weak)
    print(
        "Nonconstant examples:",
        len(actual),
        "clusters:",
        sum(sizes.values()),
        "distinct strong decorations:",
        len(flags),
        "types:",
        len(strong),
        "+",
        len(weak),
    )
    for name, F in [
        ("Tetrahedron", (2, 2, 2)),
        ("Prism3", (2, 2, 3)),
        ("Prism4", (2, 3, 5)),
    ]:
        S = LPASeed(dict(zip(X, F)), coefficients=(PARAM,), base_ring=ZZ)
        C = S.mutation_class(depth=9)
        assert len(C) <= 8 and all(
            U.mutate(i, inplace=False) in C for U in C for i in slots
        )
        actual[name] = code([U.cluster() for U in C])
        formulas[name] = list(map(str, F))
    models = json.loads((DATA / "rational-coordinates.json").read_text())
    catalogue = json.loads((DATA / "catalogue.json").read_text())
    assert len(catalogue) == len(models) == len(set(actual.values())) == 254
    used, seen_keys, labels = set(), set(), set()
    multiplicity = Counter()
    distribution = Counter()
    for row in catalogue:
        label = row["id"]
        key = code(row["clusters"])
        assert label not in labels and key not in seen_keys
        labels.add(label)
        seen_keys.add(key)
        assert key[:2] == (row["vertices"], row["facets"])
        assert key == convex_code(models[label]), label
        assert row["representative"] in {w["case"] for w in row["witnesses"]}
        if row["region"] == "strong":
            multiplicity[len(row["witnesses"])] += 1
        if row["region"] != "constant":
            distribution[row["vertices"]] += 1
        T = row["clusters"]
        assert 2 * row["edges"] == 3 * len(T) and len(row["faces"]) == row["facets"]
        for j, face in enumerate(row["faces"]):
            assert len(face) == len(set(face)) and set(face) == {
                i for i, t in enumerate(T) if j in t
            }
            assert all(
                len(set(T[a]) & set(T[b])) == 2
                for a, b in zip(face, face[1:] + face[:1])
            )
        hist = Counter(map(len, row["faces"]))
        assert row["face_counts"] == {str(n): hist[n] for n in (3, 4, 5, 6, 8)}
        for witness in row["witnesses"]:
            k = witness["case"]
            assert k not in used and actual[k] == key, (k, label)
            assert formulas[k] == witness["seed"]
            assert row["region"] == (
                "strong" if k in realised else "boundary" if k in sizes else "constant"
            )
            used.add(k)
    assert used == set(actual) and seen_keys == set(actual.values())
    print(
        "All 570 examples agreed with the catalogue. Checked 254 distinct types and exact convex hulls."
    )
    print("Component multiplicities", sorted(multiplicity.items()))
    print("Types with nonconstant exchange polynomials", sorted(distribution.items()))
    print("Witness replay complete in %.1fs" % (monotonic() - start), flush=True)
    return realised


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
