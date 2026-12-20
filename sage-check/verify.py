"""Run both Sage calculations independently, then compare the full words."""

import csv
import sys
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory

import upper
from sage.all import QQ, Polyhedron


@cache
def mask(P):
    """Convert vertices from the witness run to the upper run's lattice encoding."""
    points = Polyhedron(vertices=P, base_ring=QQ).integral_points()
    assert all(0 <= x <= 6 and 0 <= y <= 6 for x, y in points)
    return sum(1 << int(x + 7 * y) for x, y in points)


@cache
def encode(state):
    return tuple(t for P, m, n in state for t in (mask(P), m, n))


def match(path, realised):
    with (path / "flags.csv").open() as file:
        reader = csv.reader(file)
        next(reader)
        rows = [tuple(map(int, line)) for line in reader]
    flags = {r[1]: r for r in rows}
    assert len(flags) == len(rows) == 68332
    with (path / "orbits.csv").open() as file:
        totals = {int(r["orbit"]): int(r["fibre"]) for r in csv.DictReader(file)}
    assert {k for k, m in totals.items() if m} == set(realised)

    def cycle(v, k):
        w = v
        word = []
        for _ in range(flags[v][17 + k]):
            word.append(flags[w][2:11])
            a = flags[w][11 + (k + 1) % 3]
            w = flags[a][14 + k]
        assert w == v
        return tuple(word)

    predicted = defaultdict(dict)
    for v, r in flags.items():
        if totals[r[0]]:
            words = tuple(cycle(v, k) for k in range(3))
            part = predicted[r[0]]
            assert words not in part
            part[words] = v

    def key(words):
        return tuple(tuple(map(encode, w)) for w in words)

    matched = 0
    for k, (start, first, freq) in realised.items():
        assert predicted[k][key(first)] == start
        actual = Counter({key(W): m for W, m in freq.items()})
        assert len(actual) == len(freq)
        assert actual == Counter(dict.fromkeys(predicted[k], totals[k]))
        matched += len(actual)
    assert matched == 67708
    print(
        "Matched all",
        matched,
        "positive decorations, their starting labels, and their fibre sizes.",
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1:] not in ([], ["--save"]):
        raise SystemExit("sage -python sage-check/verify.py [--save]")
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        upper.main(path)
        import replay

        realised = replay.main()
        match(path, realised)
        if sys.argv[1:]:
            dest = Path(__file__).resolve().parent / "output"
            dest.mkdir(exist_ok=True)
            for name in ("flags.csv", "orbits.csv"):
                (dest / name).write_bytes((path / name).read_bytes())
        print("Sage verification passed.")


if __name__ == "__main__":
    main()
