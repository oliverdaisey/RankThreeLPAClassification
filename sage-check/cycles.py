"""Section 6. Cycle tests, decorations, and the induced mutation relation.

E[v][i] lists neighbours in direction i. flip[v][k] acts by swapping the
two labels other than k. L[v][k] is the link length at k. State numbers
are left unchanged by deletions.
"""

from collections import defaultdict
from itertools import product

from polygons import CYCLIC, SLOTS, SWAP


def check(E, flip, L):
    for v, row in E.items():
        for i, j, k in CYCLIC:
            assert len(set(row[i])) == len(row[i])
            for w in row[i]:
                assert v in E[w][i]
                assert L[v][j] == L[w][j] and L[v][k] == L[w][k]
            z = flip[v][i]
            assert flip[z][i] == v and flip[flip[z][j]][i] == flip[v][k]
            for a, b in enumerate(SWAP[i]):
                assert L[v][a] == L[z][b]
                assert {flip[w][i] for w in row[a]} == set(E[z][b])


def trim(E):
    while True:
        keep = {v for v in E if all(E[v])}
        if len(keep) == len(E):
            return E
        E = {
            v: tuple(tuple(w for w in step if w in keep) for step in row)
            for v, row in E.items()
            if v in keep
        }


def words(E, flip, L, v, k):
    """Allow repeated states. Close the last edge in the original labels."""
    i = (k + 1) % 3
    f = L[v][k]

    def extend(path):
        following = E[path[-1]][i]
        if len(path) == f:
            if flip[v][k] in following:
                yield path
        else:
            for w in following:
                yield from extend(path + (flip[w][k],))

    return extend((v,))


def size(E):
    return len(E), sum(len(step) for row in E.values() for step in row)


def stabilise(E, flip, L):
    trace = []
    while True:
        E = trim(E)
        check(E, flip, L)
        new = {}
        for v in E:
            forward = [set() for i in SLOTS]
            backward = [set() for i in SLOTS]
            for k, i, j in CYCLIC:
                for w in words(E, flip, L, v, k):
                    forward[i].add(flip[w[1]][k])
                    backward[j].add(flip[w[-1]][k])
            new[v] = tuple(tuple(sorted(forward[i] & backward[i])) for i in SLOTS)
            assert all(set(new[v][i]) <= set(E[v][i]) for i in SLOTS)
        trace.append(size(new))
        print("Cycle test", *trace[-1], flush=True)
        if new == E:
            return new, trace
        E = new


def decorate(E, flip, L):
    labels = []
    for v in E:
        lists = [list(words(E, flip, L, v, k)) for k in SLOTS]
        for W in product(*lists):
            if all(flip[W[j][-1]][j] == flip[W[k][1]][k] for i, j, k in CYCLIC):
                labels.append(W)
    number = {W: v for v, W in enumerate(labels)}
    assert len(number) == len(labels)

    def change(w, origin, k):
        return tuple(flip[w[(origin - t) % len(w)]][k] for t in range(len(w)))

    # Transpose the labels, reversing each cyclic word.
    rename = [
        tuple(number[tuple(change(W[t], 0, i) for t in SWAP[i])] for i in SLOTS)
        for W in labels
    ]
    lengths = [L[W[0][0]] for W in labels]
    # The two shared words determine every permitted crossing.
    by_pair = defaultdict(list)
    for v, W in enumerate(labels):
        for i, j, k in CYCLIC:
            by_pair[i, W[j], W[k]].append(v)
    neighbours = {}
    for v, W in enumerate(labels):
        neighbours[v] = tuple(
            tuple(by_pair.get((i, change(W[j], -1, j), change(W[k], 1, k)), ()))
            for i, j, k in CYCLIC
        )
    print("Decorated relation", *size(neighbours), flush=True)
    assert size(neighbours) == (71332, 218637)
    return labels, neighbours, rename, lengths


def terminal(states, E, flip, L):
    E, trace = stabilise(E, flip, L)
    assert trace == [
        (50638, 175599),
        (48442, 172374),
        (48406, 172194),
        (48382, 172158),
        (48382, 172158),
    ]
    W, F, swap, links = decorate(E, flip, L)
    F, trace = stabilise(F, swap, links)
    assert trace == [(68332, 204996)] * 2
    assert all(len(e) == 1 for row in F.values() for e in row)
    # Each recorded word must be exactly the walk induced by the final graph.
    for v in F:
        for k in SLOTS:
            (actual,) = words(F, swap, links, v, k)
            assert tuple(W[u][0][0] for u in actual) == W[v][k]
    ids = {v: i for i, v in enumerate(sorted(F))}
    base = [states[W[v][0][0]] for v in ids]
    step = [tuple(ids[e[0]] for e in F[v]) for v in ids]
    trans = [tuple(ids[t] for t in swap[v]) for v in ids]
    return base, step, trans, [links[v] for v in ids]
