"""Replay a supplied compression log using padded mask and port circuits.

An adjacency map supplies the unpriced log. Check each circuit round against
integer substitution, including disabled ports, and compare the final live
forest with the existing transition audit's independent contraction routine.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from random import Random


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


gather, reference = load("gather"), load("transition")
equal, switch = gather.equal, gather.switch
wires, value = gather.wires, gather.value


def price(v, m, d):
    masks = (v+m)*(2*d+4)
    opposite = 2*m*3*d + (2*d+1+3*d)
    ports = 2*m*(2*d+2+3*d)
    return v*(masks+opposite+ports)


def commands(vertices, terminals, tree):
    """Choose from live adjacency lists. A tied score favors the larger ID."""
    adjacent = {x: {} for x in vertices}
    for i, (x, y, _, _) in tree.items():
        assert x != y
        adjacent[x][i], adjacent[y][i] = y, x
    while True:
        eligible = (x for x, neighbors in adjacent.items()
                    if x not in terminals and len(neighbors) <= 2)
        x = min(eligible, default=None)
        if x is None:
            return
        neighbors = adjacent.pop(x)
        if not neighbors:
            yield x, None
            continue
        i = max(neighbors, key=lambda j: (tree[j][2], tree[j][3], j))
        y = neighbors.pop(i)
        del adjacent[y][i]
        for j, z in neighbors.items():
            assert z != y
            adjacent[y][j], adjacent[z][j] = z, y
        yield x, i


def erase(g, mask, present, name):
    hits = [g.both(present, equal(g, name, wires(len(name), j))) for j in range(len(mask))]
    return hits, [g.both(old, g.xor(hit, 1)) for old, hit in zip(mask, hits, strict=True)]


def step(g, d, vertices, kept, ports, x, i):
    """Command fields have separate presence bits. An idle has both clear."""
    name = wires(d, 0 if x is None else x)
    edge = wires(d, 0 if i is None else i)
    _, vertices = erase(g, vertices, x is not None, name)
    hits, kept = erase(g, kept, i is not None, edge)
    left = right = [0]*d
    for j in reversed(range(len(hits))):
        left = switch(g, hits[j], ports[2*j], left)
        right = switch(g, hits[j], ports[2*j+1], right)
    other = switch(g, equal(g, left, name), right, left)
    ports = [switch(g, g.both(i is not None, equal(g, old, name)), other, old) for old in ports]
    return vertices, kept, ports


def replay(d, v, edges, vertices, tree, log, stats):
    g = gather.gate.Gates()
    m = len(edges)
    present = [int(j in vertices) for j in range(v)]
    kept = [int(j in tree) for j in range(m)]
    expected = [x for e in edges for x in e[:2]]
    ports = [wires(d, x) for x in expected]
    live, ids = set(vertices), set(tree)
    redirects = Counter()
    assert len(log) <= v
    for x, i in log + [(None, None)]*(v-len(log)):
        present, kept, ports = step(g, d, present, kept, ports, x, i)
        if x is not None:
            live.remove(x)
            incident = [j for j in ids if x in expected[2*j:2*j+2]]
            if i is None:
                assert not incident
                stats["isolates"] += 1
            else:
                assert i in incident and len(incident) <= 2
                if len(incident) == 2 and edges[incident[0]][2:] == edges[incident[1]][2:]:
                    assert i == max(incident)
                    stats["degree-two ties"] += 1
                a, b = expected[2*i:2*i+2]
                y = b if a == x else a
                assert y in live
                stats["first port" if a == x else "second port"] += 1
                ids.remove(i)
                for j, z in enumerate(expected):
                    if z == x:
                        expected[j] = y
                        if j//2 in ids:
                            redirects[j] += 1
                        elif j//2 != i:
                            stats["disabled redirects"] += 1
        assert present == [j in live for j in range(v)]
        assert kept == [j in ids for j in range(m)]
        assert list(map(value, ports)) == expected
    assert g.count == price(v, m, d)
    stats["compression runs"] += 1
    stats["compression gates"] += g.count
    stats["commands"] += len(log)
    stats["idle rounds"] += v-len(log)
    stats["live redirects"] += sum(redirects.values())
    stats["repeated ports"] += sum(count > 1 for count in redirects.values())
    ends = [(value(ports[2*j]), value(ports[2*j+1])) for j in range(m)]
    return present, kept, ends, g.count


def check(d, v, edges, keep, passed, terminals, stats):
    """On rejection keep all original port words, with both masks empty."""
    m = len(edges)
    assert m == len(keep) and max(v, m) < 2**d
    assert all(0 <= x < v for e in edges for x in e[:2])
    vertices = set(range(v)) if passed else set()
    tree = {i: edge for i, edge in enumerate(edges) if passed and keep[i]}
    log = list(commands(vertices, terminals, tree))
    if not passed:
        assert not log
        stats["rejected runs"] += 1
    present, kept, ends, gates = replay(d, v, edges, vertices, tree, log, stats)
    reference.contract(vertices, terminals, tree, Counter())
    assert present == [x in vertices for x in range(v)]
    assert {i: (*ends[i], *edges[i][2:]) for i in range(m) if kept[i]} == tree
    return present, kept, ends, gates


def small():
    stats = Counter()
    for v in range(4):
        pairs = list(combinations(range(v), 2))
        for choices in product((0, 1, 2), repeat=len(pairs)):
            # A retained pair has either orientation. Omit the triangle.
            keep = [c != 0 for c in choices]
            if sum(keep) == 3:
                continue
            for tied in (False, True):
                edges = [(*(p if choices[i] != 2 else p[::-1]), 0 if tied else v-i, 1)
                         for i, p in enumerate(pairs)]
                for bits in product((0, 1), repeat=v):
                    terminals = {x for x, bit in enumerate(bits) if bit}
                    check(v.bit_length(), v, edges, keep, True, terminals, stats)
    # The same port on occurrence 0 moves through three consecutive names.
    chain = [(3, 0, 0, 0), (0, 1, 2, 1), (2, 1, 2, 1), (2, 4, 2, 1)]
    _, kept, ends, _ = check(3, 5, chain, [1]*4, True, {3, 4}, stats)
    assert kept == [1, 0, 0, 0] and ends == [(3, 4), (4, 4), (4, 4), (4, 4)]
    check(3, 5, chain, [1]*4, False, {3, 4}, stats)
    assert all(stats[k] for k in ("isolates", "degree-two ties", "first port", "second port",
                                  "idle rounds", "disabled redirects", "repeated ports"))
    print("Small compression logs", stats)


def wider():
    rng, stats = Random(19731), Counter()
    for b in (0, 1, 2, 3, 5, 9):
        v, m = 7*b+1, 6*b+1
        for trial in range(8):
            # Randomly orient a rooted forest and intersperse inactive records.
            records = []
            for x in range(1, min(m+1, v)):
                pair = (x, rng.randrange(x))
                records.append((rng.randrange(2), pair if rng.randrange(2) else pair[::-1]))
            records.extend((0, (0, 0)) for _ in range(m-len(records)))
            rng.shuffle(records)
            edges = [(*p, rng.randrange(3), rng.randrange(2)) for _, p in records]
            keep = [on for on, _ in records]
            terminals = {x for x in range(v) if rng.randrange(4) == 0}
            check(v.bit_length(), v, edges, keep, trial != 0, terminals, stats)
    print("Boundary compression logs", stats)


if __name__ == "__main__":
    small()
    wider()
