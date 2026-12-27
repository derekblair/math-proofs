"""Translate vertex words to unary slots and compare every output bit.

The translator sees the preorder string, word width, slot count and depth.
Only the reference gets the bag maps. Both use the same normalized tree,
endpoint orientation convention and little-endian vertex codes.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

spec = spec_from_file_location("producer", Path(__file__).with_name("urm-producer-audit.py"))
producer = module_from_spec(spec)
spec.loader.exec_module(producer)
gate, layout, radix = producer.gate, producer.layout, producer.link.radix


def named(tree, v, i):
    node = tree[i]
    if not node.children:
        return bytes([0, 0])
    if len(node.children) == 2:
        return bytes([0, 1]) + b"".join(named(tree, v, j) for j in node.children)
    j, = node.children
    if node.edge:
        pair = node.edge[::(-1 if i % 2 else 1)]
        head = bytes([1, 1]) + b"".join(bytes(gate.wires(v, x)) for x in pair)
    else:
        x, = set(node.bag) ^ set(tree[j].bag)
        head = bytes([1, 0, x in tree[j].bag]) + bytes(gate.wires(v, x))
    return head + named(tree, v, j)


def address(circuit, bank, key):
    """An absent key asks for a vacancy. First success wins the entire bus."""
    b = len(bank)
    out = [0]*b
    for i in reversed(range(b)):
        live, *word = bank[i]
        if key is None:
            hit = circuit.xor(live, 1)
        else:
            hit = circuit.both(live, layout.equal(circuit, word, key, 1))
        hot = [int(j == i) for j in range(b)]
        out = layout.push(circuit, hit, hot, out)
    return out


def translate(bits, v, b, depth):
    circuit = gate.Gates()
    pos, out, stats = 0, bytearray(), Counter()
    empty = [0]*(v+1)

    def pull(n):
        nonlocal pos
        pos += n
        assert pos <= len(bits)
        return bits[pos-n:pos]

    def select(bank, key):
        hot = address(circuit, bank, key)
        assert sum(hot) == 1
        for i, selected in enumerate(hot):
            stats["tag probes"] += 1
            out.append(1-selected)
            if selected:
                if key is None and any(x[0] for x in bank[i+1:]):
                    stats["holes filled"] += 1
                return hot

    def visit(bank, fuel):
        assert fuel > 0
        stats["nodes"] += 1
        a, c = pull(2)
        out.extend((a, c))
        if not a:
            if c:
                stats["joins"] += 1
                visit(bank, fuel-1)
                visit(bank, fuel-1)
            else:
                assert all(not row[0] for row in bank)
            return
        if c:
            x, y = pull(v), pull(v)
            stats["reversed" if gate.value(x) > gate.value(y) else "forward"] += 1
            select(bank, x)
            select(bank, y)
            out.extend(x+y)
        else:
            drop, = pull(1)
            out.append(drop)
            word = pull(v)
            hot = select(bank, None if drop else word)
            new = [1, *word] if drop else empty
            bank = [layout.push(circuit, h, new, row)
                    for h, row in zip(hot, bank, strict=True)]
        visit(bank, fuel-1)

    visit([empty]*b, depth)
    stats.update(inputs=pos, outputs=len(out), gates=circuit.count)
    return out, bits[pos:], stats


def check(q, edges, bags, parents, totals):
    tree = radix.normalize(q, edges, bags, parents)
    d, v = len(tree), max(1, q.bit_length())
    source = named(tree, v, d-1)
    suffix = bytes([0, 1, 1, 0, 1]) + source
    # Derive the independent price from differences of actual bags.
    adds = drops = 0
    for node in tree:
        if len(node.children) == 1 and not node.edge:
            if len(node.bag) > len(tree[node.children[0]].bag):
                adds += 1
            else:
                drops += 1
    edges_n = len(edges)
    assert len(source) == 2*d + (1+v)*(adds+drops) + 2*v*edges_n
    assert len(source) <= d*(2+2*v)
    width = max(1, max(len(node.bag) for node in tree))
    for b in (width, width+2):
        out, rest, stats = translate(source+suffix, v, b, d)
        maps = radix.fiber.schedule(tree, b)
        assert out == producer.outline(tree, maps, v, d-1)
        assert rest == suffix and stats["inputs"] == len(source) and stats["nodes"] == d
        assert len(out) == 2*d + adds+drops + 2*v*edges_n + stats["tag probes"]
        assert stats["tag probes"] <= b*(adds+drops+2*edges_n)
        assert len(out) <= d*(2+2*b+2*v)
        lookup, vacant, update = b*(2*v+2+3*b), b*(1+3*b), b*3*(v+1)
        assert stats["gates"] == ((adds+2*edges_n)*lookup + drops*vacant
                                  + (adds+drops)*update)
        assert stats["gates"] <= d*max(2*lookup, lookup+update)
        # The dense portion includes a record for each diagonal, even
        # with no introduced edges. Use eight weight bits as in producer.
        length = len(source) + q*(q+1)//2 * (4+max(1, edges_n.bit_length())+8)
        assert d+q+edges_n <= length
        assert b-1+8+d+q+edges_n+2 <= (length+8+2) << b
        log = (b+1).bit_length()-1
        twice = 2*layout.attempt_bits(b)
        assert twice == (74*b+10)*log + 236*b+34 <= 270*b*(log+1)
        totals.update(stats)
        totals["trees"] += 1


def main():
    totals = Counter()
    for q in range(5):
        pairs = list(combinations(range(q), 2))
        for mask in product((0, 1), repeat=len(pairs)):
            edges = [e for e, take in zip(pairs, mask) if take]
            check(q, edges, [range(q)], [None], totals)
    # Each child inherits the same live entries, then frees different slots.
    check(6, [(0, 1), (0, 3), (2, 4), (1, 5)],
          [(0, 1, 2), (0, 3), (2, 4), (1, 5)], [None, 0, 0, 0], totals)
    for q in (7, 8, 9, 15, 16, 17):
        check(q, [(i, i+1) for i in range(q-1)], [(i, i+1) for i in range(q-1)],
              [None]+list(range(q-2)), totals)
    assert all(totals[k] for k in ("joins", "holes filled", "forward", "reversed"))
    print("Allocation", totals)


if __name__ == "__main__":
    main()
