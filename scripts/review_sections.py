"""From the project root run sage -python scripts/review_sections.py.

Recompute all rounded sections from the two boundary chains. Check two
diagnostic seeds, including rejection of deliberately incorrect updates.
"""

import sys
from math import floor, ceil

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0, "sage-check")
from polygons import lattice, polygons, sections, mask, shifted
from ambient import X, R, monic, mutate, check_polygons, support
from fractions import Fraction
from collections import Counter


def chains(P):
    def half(pts, sign):
        result = []
        for x, y in pts:
            while len(result) > 1:
                a, b = result[-2]
                c, d = result[-1]
                if sign * ((c - a) * (y - b) - (x - a) * (d - b)) > 0:
                    break
                result.pop()
            result.append((x, y))
        return result

    heights = {}
    for x, y in lattice(P):
        heights.setdefault(x, []).append(y)
    for fn, d in ((min, 1), (max, -1)):
        V = half(sorted((x, fn(h)) for x, h in heights.items()), d)
        Y = {x: Fraction(y) for x, y in V}
        for (a, b), (c, e) in zip(V, V[1:]):
            for x in range(a + 1, c):
                Y[x] = Fraction(b * (c - x) + e * (x - a), c - a)
        yield [Y[x] for x in range(len(Y))]


C = Counter()
for P in polygons():
    a, b = chains(P)
    lo, hi = sections(P)
    assert tuple(map(ceil, a)) == lo
    assert tuple(map(floor, b)) == hi
    assert {(x, y) for x, h in enumerate(lo) for y in range(h, hi[x] + 1)} == set(
        lattice(P)
    )
    C["polygons"] += 1
    C["columns"] += len(lo)
    C["no integer point"] += sum(l > h for l, h in zip(lo, hi))
print(C)

assert C == {"polygons": 58301, "columns": 298416, "no integer point": 990}

x, y, z = X
U = tuple((x, R.one()) for x in X)
for g in [z + x**2, x**2 + (1 + z) ** 2]:
    F = tuple(map(monic, [1 + y + z, g, 1 + x]))
    _, G = mutate(U, F, 0)
    check_polygons(F, G, 0)
    if g == z + x**2:
        P = mask([(0, 1), (2, 0)])
        assert sections(P) == ((1, 1, 0), (1, 0, 0))
        candidates = dict(shifted(P, 0, 1, None))
        assert (1, 1) in lattice(candidates[2])
        assert not any(t[0] == 1 for t in support(G[1]))
        assert G[1] == z * x**2 + (1 + z) ** 2
        print("Missing support point present in the transformed hull.")
    else:
        assert G[1] == x**2 + 1
        print("Entire repeated prime power removed.")
    broken = list(G)
    broken[1] += z**3
    try:
        check_polygons(F, broken, 0)
    except AssertionError:
        print("Corrupted output rejected.")
    else:
        raise AssertionError("Corrupted hull accepted")
