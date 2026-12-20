"""Sections 5 and 6. Generate the labelled relation without reading any files.

A row is (P,m,n), where P records ALL lattice points of its Newton polygon.
Its coordinates are the next and previous labels in cyclic order.
"""

from collections import defaultdict
from functools import cache
from itertools import product
from math import prod

from sage.all import QQ, Polyhedron

SLOTS = range(3)
CYCLIC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
# The three transpositions indexed by their fixed label.
SWAP = ((0, 2, 1), (2, 1, 0), (1, 0, 2))


def mask(points):
    return sum(1 << (x + 7 * y) for x, y in points)


@cache
def lattice(P):
    return tuple((t % 7, t // 7) for t in range(49) if P & (1 << t))


@cache
def transpose(P):
    return mask((y, x) for x, y in lattice(P))


@cache
def reverse(row):
    P, m, n = row
    return transpose(P), n, m


@cache
def width(P):
    return max(x for x, y in lattice(P))


def height(P):
    return width(transpose(P))


def polygons():
    """Delete one exposed vertex at a time. Sage computes vertices over QQ."""
    rectangle = tuple(product(range(7), range(4)))
    todo = [rectangle]
    seen = {rectangle}
    for points in todo:
        for v in Polyhedron(vertices=points, base_ring=QQ).vertices():
            vertex = tuple(map(int, v))
            rest = tuple(p for p in points if p != vertex)
            if len(rest) < 2 or min(x for x, y in rest) or min(y for x, y in rest):
                continue
            if rest not in seen:
                seen.add(rest)
                todo.append(rest)
    masks = set(map(mask, seen))
    return masks | {transpose(P) for P in masks}


def orders(P, opposite, b, c):
    """Lemma 5.2, in the direction of the first coordinate of P."""
    if opposite:
        return (0,)
    if width(P) == 0:
        return (0, 1) if height(P) == b else (0,)
    assert b > 0 and c > 0
    upper = max(b * x + y for x, y in lattice(P))
    return tuple(m for m in range(height(P) // b + 1) if c * (upper - b * m) <= 3)


def degree_matrices():
    for a, b, c, d, e, f in product(range(7), repeat=6):
        D = ((0, a, b), (c, 0, d), (e, f, 0))
        if (
            all(any(r) for r in D)
            and all(any(r) for r in zip(*D))
            and all(D[i][j] * D[j][i] < 4 for i, j, k in CYCLIC)
        ):
            yield D


@cache
def sections(P):
    """At integer abscissae return ceil(lower), floor(upper), even in gaps."""
    pts = lattice(P)
    lo, hi = [], []
    for x in range(width(P) + 1):
        low = [y for a, y in pts if a == x]
        high = low.copy()
        for a, y in pts:
            for b, z in pts:
                if a < x < b:
                    num = y * (b - x) + z * (x - a)
                    low.append(-((-num) // (b - a)))
                    high.append(num // (b - a))
        lo.append(min(low))
        hi.append(max(high))
    return tuple(lo), tuple(hi)


@cache
def shifted(P, l, u, forced):
    """All permitted (height, polygon) pairs from Proposition 5.3."""
    lo, hi = sections(P)
    lower = [a + p * l for p, a in enumerate(lo)]
    upper = [b + p * u for p, b in enumerate(hi)]
    L, U, D = min(lower), max(upper), width(P)
    out = []
    for H in range(7):
        C = U - L - H
        if C < 0 or (forced is not None and C != forced):
            continue
        pts = [
            (D - p, y)
            for p in range(D + 1)
            for y in range(lower[p] - L, upper[p] - U + H + 1)
        ]
        if not pts or min(y for x, y in pts) != 0 or max(y for x, y in pts) != H:
            continue
        if min(x for x, y in pts) == 0 and max(x for x, y in pts) == D:
            out.append((H, mask(pts)))
    return tuple(out)


@cache
def zero_face(P):
    heights = [y for x, y in lattice(P) if x == 0]
    return min(heights), max(heights)


def update(mutating, other):
    """Both rows have the other label first and the third label second."""
    A, _, n = mutating
    P, m, _ = other
    if width(P) == 0:
        return ((height(P), P),)
    a, b = zero_face(A)
    forced = None
    if a == b:
        forced = 0
    if width(A) == 0:
        forced = m * (b - a)
    return shifted(P, a - n, b - n, forced)


def alternatives(s, i, j, k):
    # Resulting axes (i,k) for row j and (i,j) for row k.
    return update(s[i], reverse(s[j])), update(reverse(s[i]), s[k])


def locally_possible(s):
    for i, j, k in CYCLIC:
        if width(s[i][0]) == height(s[j][0]) == 0 and s[i][1] != s[j][2]:
            return False
        X, Y = alternatives(s, i, j, k)
        # The options are sorted by height. The least product tests existence.
        if not X or not Y or X[0][0] * Y[0][0] >= 4:
            return False
    return True


def enumerate_states():
    shapes = defaultdict(list)
    all_polygons = polygons()
    print("Lattice polygons", len(all_polygons), flush=True)
    assert len(all_polygons) == 58301
    for P in all_polygons:
        shapes[width(P), height(P)].append(P)

    @cache
    def rows(a, b, c, d, e, f):
        # Degrees ij, ik, ji, jk, ki, kj in this order.
        return [
            (P, m, n)
            for P in shapes[a, b]
            for m in orders(P, c, d, e)
            for n in orders(transpose(P), e, f, c)
        ]

    matrices = nonempty = candidates = 0
    states = []
    for D in degree_matrices():
        matrices += 1
        lists = [
            rows(D[i][j], D[i][k], D[j][i], D[j][k], D[k][i], D[k][j])
            for i, j, k in CYCLIC
        ]
        if all(lists):
            nonempty += 1
            candidates += prod(map(len, lists))
            states.extend(s for s in product(*lists) if locally_possible(s))
    print(
        "Degree matrices, nonempty, row products",
        matrices,
        nonempty,
        candidates,
        flush=True,
    )
    assert (matrices, nonempty, candidates) == (2612, 712, 8314747)
    assert len(states) == 229221
    return sorted(states)


def length(s, i, j, k):
    # Link at i. The moving pair is j,k.
    a, b = width(s[j][0]), height(s[k][0])
    if a == b == 0 and s[j][1]:
        return 3
    return (4, 5, 6, 8)[a * b]


def initial():
    states = enumerate_states()
    number = {s: v for v, s in enumerate(states)}
    assert len(number) == len(states)
    by_shape = defaultdict(list)
    for v, s in enumerate(states):
        by_shape[tuple(r[0] for r in s)].append(v)
    print("Local states, polygon triples", len(states), len(by_shape), flush=True)
    assert len(by_shape) == 180009
    flip = [
        tuple(number[tuple(reverse(s[t]) for t in perm)] for perm in SWAP)
        for s in states
    ]
    lengths = [tuple(length(s, *triple) for triple in CYCLIC) for s in states]
    del number
    edges = {}
    for v, s in enumerate(states):
        directions = []
        for i, j, k in CYCLIC:
            X, Y = alternatives(s, i, j, k)
            following = []
            for (h, A), (g, B) in product(X, Y):
                if h * g >= 4:
                    continue
                key = [None] * 3
                key[i], key[j], key[k] = s[i][0], transpose(A), B
                for w in by_shape.get(tuple(key), ()):
                    if states[w][i] == s[i]:
                        following.append(w)
            directions.append(tuple(sorted(following)))
        edges[v] = tuple(directions)
    # Keep exactly the pairs allowed in both directions.
    for v in edges:
        edges[v] = tuple(
            tuple(w for w in edges[v][i] if v in edges[w][i]) for i in SLOTS
        )
    return states, edges, flip, lengths
