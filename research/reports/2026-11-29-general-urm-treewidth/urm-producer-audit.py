"""Read a slot tree and dense fields, generate raw rows, then link the program.

The producer has no access to the oracle tables. It shares the slot trials,
scan, contraction, wire conventions and Python order of local choices.
For normalization it uses direct minimization on the decoded fields, compared
with the reference slot implementation's minimization on labelled tuples.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, combinations_with_replacement
from pathlib import Path

spec = spec_from_file_location("link", Path(__file__).with_name("urm-link-audit.py"))
link = module_from_spec(spec)
spec.loader.exec_module(link)
canon = link.load("canonical-bits")
keys, gate, layout, slots = link.keys, link.gate, link.layout, link.radix.slots


def unary(n):
    return bytes([1])*n + bytes([0])


def outline(tree, maps, v, i):
    children = tree[i].children
    if not children:
        return bytes([0, 0])
    if len(children) == 2:
        return bytes([0, 1]) + b"".join(outline(tree, maps, v, j) for j in children)
    j, = children
    if tree[i].edge:
        # Exercise both endpoint orders, keeping the slots attached.
        pair = tree[i].edge[::(-1 if i % 2 else 1)]
        head = bytes([1, 1]) + b"".join(unary(maps[i][x]) for x in pair)
        head += b"".join(bytes(gate.wires(v, x)) for x in pair)
    else:
        x, = maps[i].keys() ^ maps[j].keys()
        drop = x in maps[j]
        head = bytes([1, 0, drop]) + unary(maps[j if drop else i][x])
    return head + outline(tree, maps, v, j)


def pair_tags(q, v):
    clock, circuit, words = [0]*v, gate.Gates(), []
    for _ in range(q):
        words.append(clock)
        clock, carry = link.advance(circuit, clock)
        assert not carry
    assert gate.value(clock) == q and circuit.count == 5*v*q
    return [x+y for i, x in enumerate(words) for y in words[i:]]


def read(bits, q, b, v, s, depth):
    pos, pairs = 0, []

    def pull(n):
        nonlocal pos
        pos += n
        assert pos <= len(bits)
        return bits[pos-n:pos]

    def slot():
        count = 0
        while pull(1)[0]:
            count += 1
        assert count < b
        return count

    def visit(d):
        assert d > 0
        a, c = pull(2)
        if not a:
            return (("join",), [visit(d-1), visit(d-1)]) if c else (("leaf",), [])
        if c:
            x, y = slot(), slot()
            pair = gate.value(pull(v)), gate.value(pull(v))
            pairs.append(pair)
            op = "edge", x, y, pair
        else:
            op = ("drop" if pull(1)[0] else "add"), slot()
        return op, [visit(d-1)]

    tree = visit(depth)
    data = {}
    for tag in pair_tags(q, v):
        key = gate.value(tag[:v]), gate.value(tag[v:])
        assert key not in data
        data[key] = list(pull(4+s))
    return tree, pairs, data, bits[pos:]


def raw(row):
    """Keep the occurrence order and orientation, numbering ranks by tokens."""
    bag, edges = row
    ranks = [r for r, _ in bag if r >= 0] + [r for _, _, r, _ in edges]

    def index(r):
        return sum(x < r for x in ranks) if r >= 0 else -1

    return (tuple((index(r), d) for r, d in bag),
            tuple((x, y, index(r), f) for x, y, r, f in edges))


def canonical(b, bits):
    """The older Python tags store the complement of the selection bit."""
    n, m, a, d, p, flags, r = keys.decode(b, bits)
    row = n, m, a, d, p, tuple(1-f for f in flags), r
    _, _, _, _, endpoints, mask, ranks = canon.minimum(b, row)

    def name(i):
        return i if i < b else b-1-i

    bag = tuple((ranks[i] if a[i] else -1, d[i]) for i in range(b))
    edges = tuple((name(x), name(y), ranks[b+i], 1-mask[i])
                  for i, (x, y) in enumerate(endpoints))
    return bag, edges


def trials(b, op, states, stats):
    if op[0] == "leaf":
        stats["candidate allowance"] += 1
        yield ((slots.OFF,)*b, ()), 0, 1
        return
    row = states[0]
    if op[0] == "edge":
        stats["candidate allowance"] += 2
        for take in (0, 1):
            for out in slots.edge_details(row, op[1], op[2], take, stats, present=raw):
                u, sign = out.signed()
                yield u, take, sign*(-1)**take
        return
    if op[0] == "join":
        extra = len(states[1][1])
        choices = (out for _, out in slots.combine_details(*states, stats, present=raw))
    else:
        extra = 1
        choices = slots.vertex_details(row, op[1], op[0] == "add", stats, present=raw)
    pins = sum(x >= 0 for x, _ in row[0]) + len(row[1]) + extra
    stats["candidate allowance"] += {"drop": 1, "add": (pins+1)**pins+1,
                                      "join": (pins+1)**pins}[op[0]]
    for out in choices:
        u, sign = out.signed()
        yield u, 0, sign


def produce(tree, b, v, s, m, stats, storage=None):
    tape, tables = bytearray(), []
    circuit = gate.Gates()

    def visit(node):
        op, sub = node
        tape.extend((bool(sub), len(sub) == 2))
        children = [visit(c) for c in sub]
        payloads = []
        edge = op[0] == "edge"
        code = layout.orient(circuit, v, op[3]) if edge else [0]*(2*v)

        def group(todo, states):
            if todo:
                rows = todo[0]
                if storage is not None:
                    # At a join the recursive call scans the right side anew
                    # for each left key, even when the right side is empty.
                    side = ("right" if states else "left") if len(sub) == 2 else op[0]
                    rows = storage.scan(b, side, rows)
                actions, count = bytearray(), 0
                for key in rows:
                    actions.extend(group(todo[1:], states+(key,)))
                    count += 1
                return unary(count) + actions
            choices = list(trials(b, op, states, stats))
            stats["empty groups"] += not choices
            result = bytearray(unary(len(choices)))
            for u, take, sign in choices:
                payloads.append(keys.tag(u))
                result.extend((edge, take))
                result.extend(code)
                result.extend(gate.wires(s, 1 << (s-1)))
                result.extend(gate.wires((m+1)**2, sign << ((m+1)*take)))
            return result

        actions = group(children, ())
        tape.extend(unary(len(payloads)))
        tape.extend(b"".join(payloads))
        tape.extend(actions)
        # List reference for the independently accumulated marked table.
        before_tests, before_gates = stats["tests"], stats["gates"]
        table = []
        for bits in reversed(payloads):
            key = canonical(b, bits)
            stats["raw rows"] += 1
            stats["changed"] += keys.tag(key) != bits
            if keys.scan(key, table, stats) == len(table):
                table.append((keys.tag(key), key))
        tables.append([key for _, key in table])
        if storage is None:
            return tables[-1]
        return storage.collect(b, payloads, canonical, tables[-1],
                               stats["tests"]-before_tests, stats["gates"]-before_gates)

    visit(tree)
    assert circuit.count == m*12*v
    return tape, tables


def normalize_script(data, b):
    children, payloads, groups = data
    return ([normalize_script(c, b) for c in children],
            [keys.tag(canonical(b, x)) for x in payloads], groups)


def check(edges, bags, totals, storage=None):
    q = max((x for bag in bags for x in bag), default=-1)+1
    tree = link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
    b = max(1, max(len(node.bag) for node in tree))
    maps = link.radix.fiber.schedule(tree, b)
    m, v, s = len(edges), max(1, q.bit_length()), max(1, len(edges).bit_length())+8
    depth, exponent = len(tree), layout.attempt_bits(b)
    lead = outline(tree, maps, v, len(tree)-1)
    dense = {e: gate.wires(4+s, (j+1)*137) for j, e in
             enumerate(combinations_with_replacement(range(q), 2))}
    bits = lead + b"".join(bytes(field) for field in dense.values())
    assert len(bits) <= depth*(2+2*b+2*v)+q*q*(4+s)
    suffix = bytes([0, 1, 0, 1, 1]) + bits
    parsed, pairs, data, rest = read(bits+suffix, q, b, v, s, depth)
    assert rest == suffix and list(data.items()) == list(dense.items())
    assert sorted(tuple(sorted(e)) for e in pairs) == sorted(edges)
    layout.compare(q, pairs, s, data, 1, Counter())
    stats = Counter()
    tape, tables = produce(parsed, b, v, s, m, stats, storage)
    assert stats["candidate allowance"] <= depth << exponent
    assert len(tape) <= depth*(keys.key_limit(b)+2+2*v+s+(m+1)**2+10) << exponent
    content, used, rest = link.parse(tape+suffix, depth, b, v, s, m)
    assert used == len(tape) and rest == suffix
    content = normalize_script(content, b)

    oracle = link.assembly.Writer(sorted(edges), s, Counter())
    expected = oracle.compile(tree, maps, b)
    assert len(tables) == depth
    # Normalization numbers sibling subtrees in reverse order. The tape
    # reader emits tables in left-to-right postorder instead.
    def postorder(i):
        for child in tree[i].children:
            yield from postorder(child)
        yield i

    for i, rows in zip(postorder(depth-1), tables, strict=True):
        assert rows == [key for key, _ in expected[i]], (i, len(rows), len(expected[i]))
    assert stats["tests"] == oracle.stats["tests"]
    reference = link.script(tree, expected, maps, b, v, s, m, Counter())
    assert content == link.parse(reference, depth, b, v, s, m)[0]
    writer = link.Writer(sorted(edges), s, v, (3*depth).bit_length()+exponent, Counter())
    writer.compile(tree, maps, b, content)
    assert writer.tape == oracle.tape
    stats.update(trees=1, nodes=depth, pairs=len(data), inputs=len(bits), temporary=len(tape),
                 program=len(writer.tape), reversed=sum(x > y for x, y in pairs))
    totals.update(stats)


def main(storage=None):
    for q in [*range(33), 63, 64, 65, 127, 128, 129]:
        v = max(1, q.bit_length())
        assert pair_tags(q, v) == [layout.tag(v, e) for e in
                                   combinations_with_replacement(range(q), 2)]
    stats = Counter()

    def case(edges, bags):
        check(edges, bags, stats, storage)

    case([], [()])
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        case([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)])
    case([(0, 1), (0, 2), (0, 3)], [range(4)])
    case([(0, 1), (2, 3)], [(), (0, 1), (2, 3)])
    case([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)])
    case([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)])
    assert stats["changed"] and stats["reversed"] and stats["empty groups"]
    assert (stats["nodes"], stats["raw rows"], stats["program"]) == (129, 2042, 2535957)
    print("Producer", stats)


if __name__ == "__main__":
    main()
