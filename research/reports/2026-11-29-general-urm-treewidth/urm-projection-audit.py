"""Check indexed pin counts and the gate-level projection sign against sets.

The replay shares the slot implementation's scans and contractions. It reads
the original occurrence identifiers after contraction, computes a sign from
the masks, then feeds this sign into the producer in place of the set charge.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from random import Random
from typing import NamedTuple
from unittest.mock import patch


spec = spec_from_file_location("producer", Path(__file__).with_name("urm-producer-audit.py"))
producer = module_from_spec(spec)
spec.loader.exec_module(producer)
gate, slots = producer.gate, producer.slots


def indexed():
    """Rank counts use all tokens, even if the restriction skips some."""
    stats = Counter()
    for n in range(5):
        for ranks in product((0, 3, 8), repeat=n):
            order = sorted(ranks)
            codes = [sum(r < x for r in ranks) for x in ranks]
            for length in range(5):
                for f in product(range(n), repeat=length):
                    seen = {ranks[i] for i in f}
                    image = {codes[i] for i in f}
                    assert {order.index(x) for x in seen} == image
                    assert len(image) == len(seen)
                    stats["maps"] += 1
                    stats["empty"] += not f
                    stats["repeats"] += len(set(f)) < length
                    stats["skips"] += len(set(f)) < n
    print("Restricted rank images", stats)


def project(bound, vertices, edges, old, new, keep):
    """Scan every candidate value including zero and the top rank."""
    g = gate.Gates()
    d = bound.bit_length()
    vwords = [gate.wires(d, x) for x in vertices]
    ewords = [gate.wires(d, x) for x in edges]

    def contains(words, mask, key):
        found = 0
        for rank, enabled in zip(words, mask, strict=True):
            different = 0
            for a, b in zip(rank, key, strict=True):
                different = g.either(different, g.xor(a, b))
            found = g.either(found, g.both(enabled, g.xor(different, 1)))
        return found

    parity = 0
    all_edges = [1]*len(edges)
    for x in range(bound+1):
        key = gate.wires(d, x)
        exposed = g.either(contains(vwords, old, key), contains(ewords, all_edges, key))
        retained = g.either(contains(vwords, new, key), contains(ewords, keep, key))
        parity = g.xor(parity, g.both(exposed, g.xor(retained, 1)))
    return (-1 if parity else 1), g.count


def check(b, vertices, edges, old, new, keep, stats):
    v, m = len(vertices), len(edges)
    bound = 7*b+1
    d = bound.bit_length()
    assert v <= bound and m <= 6*b+1
    assert all(0 <= x <= bound for x in (*vertices, *edges))
    sign, cost = project(bound, vertices, edges, old, new, keep)
    before = {vertices[i] for i in range(v) if old[i]} | set(edges)
    after = {vertices[i] for i in range(v) if new[i]} | {edges[i] for i in range(m) if keep[i]}
    assert sign == (-1)**len(before - after)
    assert cost == (bound+1)*(2*((v+m)*(2*d+3)+1)+3)
    stats["tests"] += 1
    stats["gates"] += cost
    stats["negative"] += sign < 0
    stats["multiple losses"] += len(before - after) > 1
    return before, after, sign


def masks():
    stats = Counter()
    for v in range(4):
        for m in range(4-v):
            for ranks in product((0, 1, 8), repeat=v+m):
                for flags in product((0, 1), repeat=2*v+m):
                    check(1, ranks[:v], ranks[v:], flags[:v], flags[v:2*v], flags[2*v:], stats)
    print("Small projection masks", stats)
    stats, rng = Counter(), Random(19730)
    for b in (0, 1, 2, 4, 5):
        bound = 7*b+1
        for v, m in ((bound, 6*b+1), (0, 6*b+1), (bound, 0)):
            for _ in range(12):
                ranks = [rng.choice([0, bound, rng.randrange(bound+1)]) for _ in range(v+m)]
                flags = [rng.randrange(2) for _ in range(2*v+m)]
                check(b, ranks[:v], ranks[v:], flags[:v], flags[v:2*v], flags[2*v:], stats)
    print("Boundary projection masks", stats)


def recount_joins():
    """Parallel occurrences force losses, including at tied canonical keys.

    These are synthetic local inputs. The two orders of enumeration share
    the numbered forest scan, but only one reads the projection circuit.
    """
    stats = Counter()
    mirror = slots.mirror
    contract = mirror.contract
    kept = set()

    def trace(vertices, terminals, forest, counters):
        contract(vertices, terminals, forest, counters)
        kept.clear()
        kept.update(forest)

    def indexed_row(row):
        bag, edges = row
        tokens = [max(r, 0) for r, _ in bag] + [r for _, _, r, _ in edges]

        def below(rank):
            return sum(r < rank for r in tokens)

        return (tuple((below(r) if r >= 0 else -1, d) for r, d in bag),
                tuple((x, y, below(r), f) for x, y, r, f in edges))

    def compare(left, right):
        b = len(left[0])
        active = [r >= 0 for r, _ in left[0]]
        codes = sorted(mirror.join_codes(left, right))
        assert len(set(codes)) == len(codes)
        assert codes == sorted(mirror.all_codes(left, right))
        stats.update(pairs=1, codes=len(codes))
        actual, expected = [], []
        with patch.object(mirror, "contract", trace):
            for code, result in slots.combine_details(left, right, Counter(), present=indexed_row):
                it = iter(code)
                ranks = [next(it) if on else 0 for on in active]
                labels = list(it)
                mask = [i in kept for i in range(len(labels))]
                sign, _ = project(7*b+1, ranks, labels, active, active, mask)
                key = producer.canonical(b, producer.keys.tag(result.row))
                assert sign == result.signed()[1]
                assert key == slots.least(result.row)
                actual.append((code, key, sign))
        with patch.object(mirror, "join_codes", mirror.all_codes):
            for code, result in slots.combine_details(left, right, Counter()):
                count = len(mirror.signed.values(*result.row))
                loss = len(set(code))-count
                assert loss >= 0
                expected.append((code, result.row, (-1)**loss))
                stats["multiple losses"] += loss > 1
                stats["negative"] += loss % 2
        assert sorted(actual) == sorted(expected)
        stats["emitted"] += len(actual)
        stats["rejected"] += len(codes)-len(actual)
        positive = {key for _, key, sign in actual if sign == 1}
        negative = {key for _, key, sign in actual if sign == -1}
        stats["opposite sign keys"] += len(positive & negative)

    for padding in (0, 1):
        bag = ((3, 0),)*4 + (slots.OFF,)*padding
        rows = [slots.least((bag, ()))]
        for a, b, f, g in product(range(3), range(3), range(2), range(2)):
            rows.append(slots.least((bag, ((0, 1, a, f), (2, 3, b, g)))))
        for left, right in product(sorted(set(rows)), repeat=2):
            compare(left, right)
    assert all(stats[k] for k in ("negative", "multiple losses", "rejected", "opposite sign keys"))
    print("Canonical join recount", stats)


class SignedRow(NamedTuple):
    row: tuple
    sign: int

    def signed(self):
        return self.row, self.sign


def replay(edges, bags, stats):
    q = max((x for bag in bags for x in bag), default=-1)+1
    tree = producer.link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
    b = max(1, max(len(node.bag) for node in tree))
    maps = producer.link.radix.fiber.schedule(tree, b)
    m, v, s = len(edges), max(1, q.bit_length()), max(1, len(edges).bit_length())+8
    bits = producer.outline(tree, maps, v, len(tree)-1) + bytes(q*(q+1)//2*(4+s))
    parsed, _, _, rest = producer.read(bits, q, b, v, s, len(tree))
    assert not rest
    expected = producer.produce(parsed, b, v, s, m, Counter())
    original, finish, contract = producer.trials, slots.finish, slots.mirror.contract

    def trials(width, op, states, totals):
        def signed_finish(bag, records, exposed, counts, *, present):
            # Track which original occurrences survive, before renumbering.
            kept = set()

            def capture(vertices, terminals, forest, counters):
                contract(vertices, terminals, forest, counters)
                assert all(e[2:] == records[i][2:] for i, e in forest.items())
                kept.update(forest)

            with patch.object(slots.mirror, "contract", capture):
                results = list(finish(bag, records, exposed, counts, present=present))
            assert len(results) <= 1
            # A forgotten vertex remains visible in the OLD terminal mask.
            # Reserve its private position even if it has no incident edges.
            source = states[0][0] if op[0] == "drop" else bag
            private = sum(len(slots.ghosts(row[1])) for row in states) + (op[0] == "drop")
            ranks = [max(r, 0) for r, _ in source] + [0]*private
            old = [r >= 0 for r, _ in source] + [0]*private
            new = [r >= 0 for r, _ in bag] + [0]*private
            labels = [r for _, _, r, _ in records]
            mask = [i in kept for i in range(len(records))]
            before, after, sign = check(width, ranks, labels, old, new, mask, stats)
            assert exposed == before
            stats[op[0]] += 1
            if not results:
                assert not kept
                stats["rejected"] += 1
                return
            result, = results
            assert after == result.retained
            assert result.signed() == (result.row, sign)
            assert len(after) == len(slots.mirror.signed.values(*result.row))
            stats["emitted"] += 1
            stats["emitted negative"] += sign < 0
            yield SignedRow(result.row, sign)

        with patch.object(slots, "finish", signed_finish):
            yield from original(width, op, states, totals)

    with patch.object(producer, "trials", trials):
        tape, tables = producer.produce(parsed, b, v, s, m, Counter())
    assert (tape, tables) == expected
    stats.update(trees=1, nodes=len(tables), bits=len(tape))


def main():
    indexed()
    masks()
    recount_joins()
    stats = Counter()
    replay([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for selection in product((0, 1), repeat=len(pairs)):
        replay([e for e, keep in zip(pairs, selection) if keep], [range(3)], stats)
    replay([(0, 1), (0, 2), (0, 3)], [range(4)], stats)
    replay([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    replay([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    replay([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)], stats)
    assert all(stats[k] for k in ("edge", "drop", "join", "rejected", "emitted negative"))
    print("Producer with projection gates", stats)


if __name__ == "__main__":
    main()
