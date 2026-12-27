"""Check post-compression routing against sorted vertex and occurrence names.

The input masks and endpoint words come from the compressed tree. The rank
words have already been reindexed. Check all fields before interpreting an
inactive bag slot as OFF or a selected bit as a Python low score bit.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random


spec = spec_from_file_location("gate", Path(__file__).with_name("urm-gate-audit.py"))
gate = module_from_spec(spec)
spec.loader.exec_module(gate)
wires, value = gate.wires, gate.value


def price(v, m, d):
    cell = 6*d+1+5*(d+1)
    tables = (v+1)*v*cell + (m+1)*m*cell + v*cell
    ports = 2*m*(2*v*cell + v*(2*d+3) + 3*(d+1))

    def gather(n, width):
        return n*n*(2*(d+1)+2+3*width)

    return 2*v + m + tables + ports + gather(v, d+3) + 3*gather(m, d+2)


def equal(g, xs, ys):
    different = 0
    for x, y in zip(xs, ys, strict=True):
        different = g.either(different, g.xor(x, y))
    return g.xor(different, 1)


def switch(g, take, xs, ys):
    return [g.xor(y, g.both(take, g.xor(x, y))) for x, y in zip(xs, ys, strict=True)]


def below(g, mask, target):
    """Count enabled identifiers strictly smaller than the target bus."""
    d = len(target)
    zero = [0]*(d+1)
    count = zero
    for i in reversed(range(len(mask))):
        inv = [g.xor(x, 1) for x in wires(d, i)]
        _, less = g.ripple(target, inv)
        count, carry = g.ripple(count, zero, g.both(mask[i], less))
        assert not carry
    return count


def addresses(g, d, mask):
    # The extra target gives the length even when no identifier survives.
    return [below(g, mask, wires(d, i)) for i in range(len(mask)+1)]


def endpoint(g, bag, private, word):
    tag = 0
    for i, enabled in enumerate(bag):
        hit = equal(g, wires(len(word), i), word)
        tag = g.either(tag, g.both(enabled, hit))
    return [tag] + switch(g, tag, below(g, bag, word), below(g, private, word))


def gather(g, d, width, mask, table, payload):
    """Reverse scan for each padded destination, including the unused suffix."""
    n = len(mask)
    result = []
    for j in range(n):
        out = [0]*width
        for i in reversed(range(n)):
            take = g.both(mask[i], equal(g, table[i], wires(d+1, j)))
            out = switch(g, take, payload[i], out)
        result.append(out)
    size = value(table[-1])
    assert size == sum(mask) and all(value(row) == 0 for row in result[size:])
    return result[:size]


def check_output_lengths(d, private_size, edge_size):
    """Test the low wires with a separate meter, even on discarded trials."""
    writer = gate.Gates()
    for length in (private_size, edge_size):
        assert len(length) == d+1 and not length[d]
        word, bits = length[:d], []
        for _ in range(1 << d):
            word, carry = writer.ripple(word, [1]*d)
            bits.append(carry)
            if not carry:
                break
        assert bits == [1]*value(length)+[0]
    assert writer.count == 5*d*(value(private_size)+value(edge_size)+2)


def circuit(d, bag, vertices, kept, ends, active, covered, low, ranks):
    g = gate.Gates()
    v, m = len(bag), len(kept)
    private = [g.both(w, g.xor(b, 1)) for w, b in zip(vertices, bag, strict=True)]
    bag_ids, edge_ids = addresses(g, d, bag), addresses(g, d, kept)
    size = below(g, private, wires(d, v))
    check_output_lengths(d, size, edge_ids[-1])
    tags = [[active[i], covered[i]] + wires(d+1, ranks[i]) for i in range(v)]
    data = [[g.xor(low[i], 1)] + wires(d+1, ranks[v+i]) for i in range(m)]
    slots = gather(g, d, d+3, bag, bag_ids, tags)
    scores = gather(g, d, d+2, kept, edge_ids, data)
    ports = []
    for side in (0, 1):
        words = [endpoint(g, bag, private, wires(d, pair[side])) for pair in ends]
        ports.append(gather(g, d, d+2, kept, edge_ids, words))

    def decode(word):
        name = value(word[1:])
        return name if word[0] else -1-name

    fields = tuple((row[0], row[1], value(row[2:])) for row in slots)
    edges = tuple((decode(x), decode(y), value(row[1:]), row[0])
                  for x, y, row in zip(*ports, scores, strict=True))
    return fields, edges, value(size), g.count


def check(d, bag, vertices, kept, ends, active, covered, low, ranks, stats):
    """Compare the gathered row, including both lengths and all inactive ranks."""
    v, m = len(bag), len(kept)
    assert v < 2**d and m < 2**d
    assert v == len(vertices) == len(active) == len(covered)
    assert m == len(ends) == len(low)
    assert len(ranks) == v+m and all(0 <= x < 2**(d+1) for x in ranks)
    assert all(0 <= x < 2**d for pair in ends for x in pair)
    slots, edges, size, cost = circuit(d, bag, vertices, kept, ends, active, covered, low, ranks)
    labels = [i for i in range(v) if bag[i]]
    others = [i for i in range(v) if vertices[i] and not bag[i]]
    ids = [i for i in range(m) if kept[i]]
    names = {x: j for j, x in enumerate(labels)}
    names.update({x: -1-j for j, x in enumerate(others)})
    assert all(0 <= x < v and vertices[x] for i in ids for x in ends[i])
    assert size == len(others)
    assert slots == tuple((active[x], covered[x], ranks[x]) for x in labels)
    assert edges == tuple((names[ends[i][0]], names[ends[i][1]], ranks[v+i], 1-low[i])
                          for i in ids)
    assert cost == price(v, m, d)
    stats["gather rows"] += 1
    stats["gather gates"] += cost
    stats["inactive slots"] += sum(not active[i] for i in labels)
    stats["private vertices"] += size
    stats["occurrences"] += len(ids)
    stats["parallel rows"] += len({frozenset(ends[i]) for i in ids}) < len(ids)
    stats["moved occurrences"] += sum(i != j for j, i in enumerate(ids))
    stats["high ranks"] += sum(x >= 2**d for _, _, x in slots)
    stats["high ranks"] += sum(x >= 2**d for _, _, x, _ in edges)
    return slots, edges, cost


def exercise(d, bag, vertices, kept, rng, stats):
    v, m = len(bag), len(kept)
    live = [i for i in range(v) if vertices[i]]
    ends = [tuple(rng.choice(live) for _ in range(2)) if on else (2**d-1, 0) for on in kept]
    active = [on and rng.randrange(2) for on in bag]
    covered = [rng.randrange(2) for _ in bag]
    low = [rng.randrange(2) for _ in kept]
    # Make one enabled rank as large as possible to exercise the extra bit.
    enabled = [i for i, on in enumerate((*bag, *kept)) if on]
    ranks = [rng.randrange(1 << (d+1)) for _ in range(v+m)]
    if enabled:
        ranks[rng.choice(enabled)] = len(enabled)-1
    check(d, bag, vertices, kept, ends, active, covered, low, ranks, stats)


def main():
    rng, stats = Random(19731), Counter()
    for v, m in product(range(4), repeat=2):
        for flags in product((0, 1), repeat=2*v+m):
            bag, vertices, kept = flags[:v], flags[v:2*v], flags[2*v:]
            if any(kept) and not any(vertices):
                continue
            exercise(max(v, m).bit_length(), bag, vertices, kept, rng, stats)
    assert all(stats[k] for k in ("inactive slots", "private vertices", "parallel rows",
                                  "moved occurrences", "high ranks"))
    print("Small gathering masks", stats)
    stats = Counter()
    for b in (0, 1, 2, 3, 4, 9):
        v, m = 7*b+1, 6*b+1
        d = v.bit_length()
        exercise(d, [1]*v, [1]*v, [1]*m, rng, stats)
        exercise(d, [0]*v, [1]*v, [0]*m, rng, stats)
        for _ in range(4):
            flags = [rng.randrange(2) for _ in range(2*v+m)]
            flags[v] = 1
            exercise(d, flags[:v], flags[v:2*v], flags[2*v:], rng, stats)
    print("Boundary gathering masks", stats)


if __name__ == "__main__":
    main()
