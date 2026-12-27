"""Compare Boolean forest masks to component merging and the slot cut test."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from random import Random
from unittest.mock import patch


spec = spec_from_file_location("producer", Path(__file__).with_name("urm-producer-audit.py"))
producer = module_from_spec(spec)
spec.loader.exec_module(producer)
score = producer.link.load("score")
wires = score.gate.wires


def price(m, d):
    cells = (2*m)**2
    return cells*(2*d+1) + m*(m*(6*(d+1)+1) + m*cells*5 + 1) + 4*m + 1


def circuit(ports, scores):
    """All endpoint and score comparisons, including diagonal pairs."""
    g = score.Signed()

    def equal(a, b):
        different = 0
        for x, y in zip(a, b, strict=True):
            different = g.either(different, g.xor(x, y))
        return g.xor(different, 1)

    initial = [[equal(x, y) for y in ports] for x in ports]
    keep = []
    for i, a in enumerate(scores):
        links = initial
        for j in reversed(range(len(scores))):
            b = scores[j]
            test = g.wins(b, a) if j < i else g.wins(a, b)
            use = g.xor(test, int(j >= i))
            s, t = 2*j, 2*j+1
            links = [[g.either(old, g.both(use, g.either(
                        g.both(row[s], links[t][y]), g.both(row[t], links[s][y]))))
                      for y, old in enumerate(row)] for row in links]
        keep.append(g.xor(links[2*i][2*i+1], 1))
    lost = 0
    for bits, ok in zip(scores, keep, strict=True):
        lost = g.either(lost, g.both(g.xor(bits[0], 1), g.xor(ok, 1)))
    passed = g.xor(lost, 1)
    return keep, passed, g.count


def reference(edges):
    """Merge component labels in descending stable order, even after loss."""
    names = {x: x for e in edges for x in e[:2]}
    kept = {}
    passed = True
    for i in sorted(range(len(edges)), key=lambda j: edges[j][2:], reverse=True):
        x, y, _, flag = edges[i]
        a, b = names[x], names[y]
        if a != b:
            kept[i] = edges[i]
            names = {x: a if k == b else k for x, k in names.items()}
        elif not flag:
            passed = False
    return kept, passed


def check(edges, b, stats):
    m, d = len(edges), (7*b+1).bit_length()
    assert m <= 6*b+1
    assert all(0 <= x < 2**d for e in edges for x in e[:3])
    ports = [wires(d, x) for edge in edges for x in edge[:2]]
    scores = [[flag]+wires(d, rank) for _, _, rank, flag in edges]
    keep, passed, cost = circuit(ports, scores)
    expected, ok = reference(edges)
    assert keep == [i in expected for i in range(m)] and passed == ok
    assert cost == price(m, d) <= price(6*b+1, d)
    stats["scans"] += 1
    stats["occurrences"] += m
    stats["gates"] += cost
    stats["failed"] += not ok
    stats["loops"] += any(x == y for x, y, _, _ in edges)
    stats["ties"] += len({e[2:] for e in edges}) < m
    stats["parallel"] += len({frozenset(e[:2]) for e in edges}) < m
    # The legacy Python contraction reads a dict in score order. Supply
    # that iteration order only after the circuit has determined the mask.
    if passed:
        return {i: edges[i] for i in sorted(range(m), key=lambda j: edges[j][2:],
                                              reverse=True) if keep[i]}
    return None


def masks():
    stats = Counter()
    choices = [(*pair, rank, flag) for pair in combinations_with_replacement(range(3), 2)
               for rank, flag in product(range(2), repeat=2)]
    for m in range(4):
        for edges in product(choices, repeat=m):
            check(edges, 1, stats)
    print("Exhaustive masks", stats)
    rng, stats = Random(197), Counter()
    for b in (1, 2, 3):
        limit = 7*b+1
        for m in (1, 2, 3, 4, 6*b+1):
            for _ in range(8):
                edges = [(rng.randrange(limit), rng.randrange(limit),
                          rng.choice([0, 1, limit, rng.randrange(limit)]),
                          rng.randrange(2)) for _ in range(m)]
                check(edges, b, stats)
    print("Wider masks", stats)


def replay(edges, bags, stats):
    q = max((x for bag in bags for x in bag), default=-1)+1
    tree = producer.link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
    b = max(1, max(len(node.bag) for node in tree))
    maps = producer.link.radix.fiber.schedule(tree, b)
    v, m = max(1, q.bit_length()), len(edges)
    s = max(1, m.bit_length())+8
    lead = producer.outline(tree, maps, v, len(tree)-1)
    bits = lead + bytes(q*(q+1)//2*(4+s))
    parsed, _, _, rest = producer.read(bits, q, b, v, s, len(tree))
    assert not rest
    expected = producer.produce(parsed, b, v, s, m, Counter())
    totals, calls = Counter(), Counter()
    original = producer.slots.mirror.scan

    def scan(vertices, records):
        edges = [records[i] for i in range(len(records))]
        result = check(edges, b, calls)
        ref = original(vertices, records)
        assert result == ref
        if ref is not None:
            assert list(result.items()) == list(ref.items())
        return result

    with patch.object(producer.slots.mirror, "scan", scan):
        tape, tables = producer.produce(parsed, b, v, s, m, totals)
    assert (tape, tables) == expected
    assert calls["scans"] <= totals["candidate allowance"]
    stats.update(calls)
    stats.update(trees=1, nodes=len(tables), bits=len(tape))


def main():
    masks()
    stats = Counter()
    replay([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for selection in product((0, 1), repeat=len(pairs)):
        replay([edge for edge, bit in zip(pairs, selection) if bit], [range(3)], stats)
    replay([(0, 1), (0, 2), (0, 3)], [range(4)], stats)
    replay([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    replay([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    replay([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)], stats)
    assert stats["scans"] and stats["failed"] and stats["ties"]
    print("Producer with forest circuit", stats)


if __name__ == "__main__":
    main()
