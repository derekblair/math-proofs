"""Compare rank reindexing gates to ordered multiset counts and gathered rows.

Every bag position contributes, including inactive padding. Private vertices
and missing occurrences can be targets but never contribute as sources.
"""
from bisect import bisect_left
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random


spec = spec_from_file_location("gate", Path(__file__).with_name("urm-gate-audit.py"))
gate = module_from_spec(spec)
spec.loader.exec_module(gate)


def circuit(d, words, enabled):
    g = gate.Gates()
    zero = [0]*(d+1)
    outputs = []
    for target in words:
        count = zero
        # The recursive count evaluates the tail before adding the head.
        for source, live in zip(reversed(words), reversed(enabled), strict=True):
            # Carry out of target + (2**d-1-source) tests strict order.
            complement = [g.xor(x, 1) for x in source]
            _, less = g.ripple(target, complement, 0)
            count, overflow = g.ripple(count, zero, g.both(live, less))
            assert not overflow
        outputs.append(gate.value(count))
    return outputs, g.count


def check(b, vertices, edges, bag, kept, stats):
    bound = 7*b+1
    d = bound.bit_length()
    v, m = len(vertices), len(edges)
    assert v <= bound and m <= bound
    ranks = (*vertices, *edges)
    assert all(0 <= x <= bound for x in ranks)
    enabled = [i in bag for i in range(v)] + [i in kept for i in range(m)]
    out, gates = circuit(d, [gate.wires(d, x) for x in ranks], enabled)
    tokens = [vertices[i] for i in sorted(bag)] + [edges[j] for j in sorted(kept)]
    ordered = sorted(tokens)
    assert out == [bisect_left(ordered, x) for x in ranks]
    gathered = [code for code, live in zip(out, enabled, strict=True) if live]
    assert gathered == [sum(y < x for y in tokens) for x in tokens]
    assert all(x % (len(tokens)+1) == x for x in gathered)
    assert gates == (v+m)**2 * (6*d+1+5*(d+1))
    stats["masks"] += 1
    stats["gates"] += gates
    stats["targets"] += len(out)
    stats["disabled targets"] += len(out)-len(gathered)
    stats["high bits"] += sum(x >= (1 << d) for x in out)
    stats["ties"] += len(set(tokens)) < len(tokens)
    return gathered


def exhaustive():
    stats = Counter()
    for v in range(4):
        for m in range(4-v):
            for values in product((0, 1, 8), repeat=v+m):
                for flags in product((0, 1), repeat=v+m):
                    bag = {i for i in range(v) if flags[i]}
                    kept = {i for i in range(m) if flags[v+i]}
                    check(1, values[:v], values[v:], bag, kept, stats)
    print("Small reindexing masks", stats)


def slots():
    stats = Counter()
    for b in range(1, 4):
        bag = range(b)
        # Insert the rank at x into the full token list for an active
        # introduction, then model a drop with each survival mask.
        for x in bag:
            for others in product((0, 1, 3), repeat=b-1):
                for rank in (0, 1, 3):
                    row = (*others[:x], rank, *others[x:])
                    edges = (rank, 3)
                    intro = check(b, row, edges, bag, range(2), stats)
                    for flags in product((0, 1), repeat=2):
                        kept = {i for i, yes in enumerate(flags) if yes}
                        # The forgotten slot is still part of B with its
                        # original rank. Its extra private copy is disabled.
                        drop = check(b, (*row, 0), edges, bag, kept, stats)
                        if len(kept) == 2:
                            assert intro == drop
                        visible = [r for i, r in enumerate(row) if i != x]
                        visible += [edges[i] for i in sorted(kept)]
                        live_codes = [code for i, code in enumerate(drop) if i != x]
                        assert len(set(live_codes)) == len(set(visible))
                        direct = [sum(y < z for y in visible) for z in visible]
                        assert live_codes == [n + (rank < z) for n, z in zip(direct, visible)]
                        stats["inactive shifts"] += direct != live_codes
    assert stats["inactive shifts"]
    print("Introduction and forget masks", stats)


def wider():
    rng, stats = Random(19730), Counter()
    for b in (0, 1, 2, 3, 4, 5, 9):
        bound = 7*b+1
        all_ids = range(bound)
        zeros = [0]*bound
        # Maximum possible count at the largest target. It can exceed
        # the capacity of the d-bit input words even before gathering.
        got = check(b, zeros, [*zeros[1:], bound], all_ids, all_ids, stats)
        assert got[-1] == 2*bound-1
        for v, m in ((bound, bound), (bound, 6*b+1), (b, 3*b)):
            for _ in range(4):
                ranks = [rng.choice((0, bound, rng.randrange(bound+1))) for _ in range(v+m)]
                kept = {j for j in range(m) if rng.randrange(2)}
                check(b, ranks[:v], ranks[v:], range(b), kept, stats)
    assert stats["high bits"] and stats["disabled targets"]
    print("Boundary reindexing masks", stats)


if __name__ == "__main__":
    exhaustive()
    slots()
    wider()
