"""Propositions 6.4 and 7.4. Run sage -python sage-check/upper.py [directory].

There are no mathematical input files. The optional argument is solely
an output directory for flags.csv and orbits.csv.
"""

import csv
import sys
from collections import Counter
from pathlib import Path
from time import monotonic

from cycles import terminal
from polygons import CYCLIC, initial
from sage.all import QQ, Graph, version


def orbits(step, trans):
    vertices = range(len(step))
    edges = {(v, w) for v in vertices for w in step[v] + trans[v] if v < w}
    graph = Graph([list(vertices), list(edges)], format="vertices_and_edges")
    parts = sorted(graph.connected_components(sort=False), key=min)
    for part in parts:
        # Give the table a reproducible order by a traversal with three
        # generators. Sage found the component using all six generators.
        walk = [min(part)]
        seen = set(walk)
        for v in walk:
            for w in (step[v][0], trans[v][2], trans[v][0]):
                if w not in seen:
                    walk.append(w)
                    seen.add(w)
        assert seen == set(part)
        yield walk


def summarise(base, step, trans, L, directory):
    table = [
        [
            "orbit",
            "id",
            "P0",
            "m01",
            "m02",
            "P1",
            "m12",
            "m10",
            "P2",
            "m20",
            "m21",
            "mut0",
            "mut1",
            "mut2",
            "swap12",
            "swap02",
            "swap01",
            "face0",
            "face1",
            "face2",
        ]
    ]
    totals = [
        ["orbit", "flags", "f3", "f4", "f5", "f6", "f8", "defect", "fibre", "clusters"]
    ]
    sizes = Counter()
    excluded, large = [], []
    positive_flags = 0
    for label, part in enumerate(orbits(step, trans), 1):
        for v in part:
            for i, j, k in CYCLIC:
                w = v
                for r in range(L[v][i]):
                    w = step[w][j if r % 2 == 0 else k]
                assert w == (trans[v][i] if L[v][i] % 2 else v)
            table.append(
                [
                    label,
                    v,
                    *(x for row in base[v] for x in row),
                    *step[v],
                    *trans[v],
                    *L[v],
                ]
            )
        counts = Counter(L[v][2] for v in part)
        assert all(Counter(L[v][i] for v in part) == counts for i in (0, 1))
        s = len(part)
        D = sum(120 // L[v][2] - 20 for v in part)
        # Independent evaluation using all three corners over QQ.
        assert D == 40 * sum(sum(QQ(1) / f for f in L[v]) - QQ(1) / 2 for v in part)
        assert D >= 0
        if D == 0:
            m = N = 0
            excluded.append(label)
        else:
            assert 480 % D == 0 and (80 * s) % D == 0
            m, N = 480 // D, 80 * s // D
            assert m * s == 6 * N
            sizes[N] += 1
            positive_flags += s
            if N > 72:
                large.append((label, s, D, m, N))
        totals.append([label, s, *(counts[f] for f in (3, 4, 5, 6, 8)), D, m, N])
    print(
        "Components, positive components, positive states",
        len(totals) - 1,
        sum(sizes.values()),
        positive_flags,
    )
    print("Zero components", excluded)
    print("Above 72 (component, s, D, m, N)", large)
    print("Maximum", max(sizes))
    assert (len(table) - 1, len(totals) - 1, sum(sizes.values()), positive_flags) == (
        68332,
        567,
        559,
        67708,
    )
    assert excluded == [521, 522, 523, 524, 554, 555, 556, 558]
    assert large == [
        (171, 258, 240, 2, 86),
        (439, 270, 240, 2, 90),
        (545, 270, 240, 2, 90),
    ]
    if directory is not None:
        directory.mkdir(exist_ok=True, parents=True)
        for name, rows in (("flags", table), ("orbits", totals)):
            with (directory / (name + ".csv")).open("w", newline="") as f:
                csv.writer(f, lineterminator="\n").writerows(rows)


def main(directory=None):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(version(), flush=True)
    started = monotonic()
    summarise(*terminal(*initial()), directory)
    print("Upper enumeration complete in %.1fs" % (monotonic() - started), flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("sage -python sage-check/upper.py [output-directory]")
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else None)
