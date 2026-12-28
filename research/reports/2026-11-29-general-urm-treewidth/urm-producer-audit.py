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
stream = link.load("stream")
frames = link.load("table-scan")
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
    return canonical_fields(b, keys.decode(b, bits))


def canonical_fields(b, fields):
    """The older Python tags store the complement of the selection bit."""
    n, m, a, d, p, flags, r = fields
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
        if storage is not None:
            before = storage.totals.copy()
            initial_visits = stats["candidate allowance"]
        built = [visit(c) for c in sub]
        if storage is not None and len(sub) == 2:
            # The last table constructed belongs to the right child.
            storage.totals["right stored"] += len(tables[-1])
        children = [rows for rows, _ in built]
        payloads = []
        emitted = Counter()
        edge = op[0] == "edge"
        code = layout.orient(circuit, v, op[3]) if edge else [0]*(2*v)

        def group(todo, states):
            block = stream.Block()
            if todo:
                rows = todo[0]
                if storage is not None:
                    # At a join the recursive call scans the right side anew
                    # for each left key, even when the right side is empty.
                    side = ("right" if states else "left") if len(sub) == 2 else op[0]
                    rows = storage.scan(b, side, rows)
                actions, count = bytearray(), 0
                for key in rows:
                    action, part = group(todo[1:], states+(key,))
                    actions.extend(action)
                    block = block.nest(part)
                    count += 1
                return unary(count) + actions, block
            result, count = bytearray(), 0
            for u, take, sign in trials(b, op, states, stats):
                bits = frames.output_row(u, keys.tag(u), emitted)
                seed = bytes([edge, take, *code, *gate.wires(s, 1 << (s-1)),
                              *gate.wires((m+1)**2, sign << ((m+1)*take))])
                block = block.send(bits, seed)
                # Side-by-side list reference, never used to form the writers.
                payloads.append(bits)
                result.extend(seed)
                count += 1
            stats["empty groups"] += not count
            return unary(count)+result, block

        actions, block = group(children, ())
        script = block.node([desc for _, desc in built])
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
        stack, writes = stream.flush(block.stack, stream.STOP)
        assert stack == b"".join(stream.MARK+x for x in reversed(payloads))+stream.STOP
        assert writes+1 == len(stack) == len(unary(len(payloads)))+sum(map(len, payloads))
        for name, amount in emitted.items():
            stats["raw writer "+name] += amount
        if storage is None:
            return tables[-1], script
        for name, amount in emitted.items():
            storage.totals["raw writer "+name] += amount
        stored = storage.drain(b, stack, len(payloads), canonical, tables[-1],
                               stats["tests"]-before_tests, stats["gates"]-before_gates)
        # Check the scan identity at every subtree, before its parent
        # consumes the root table. Count the right table once here
        # regardless of how often the left return pass calls the reader.
        delta = storage.totals-before
        visits = stats["candidate allowance"]-initial_visits
        occurrences = delta["table rows"]
        transfers = delta["table reads"]+delta["table writes"]
        assert 2*delta["table controls"] == transfers+4*occurrences
        assert occurrences+len(table)+delta["right stored"] == delta["insert misses"]+delta["right rows"]
        assert delta["right rows"] <= visits and delta["insert misses"] <= visits
        assert occurrences+len(table) <= 2*visits
        d, price = (7*b+1).bit_length(), frames.raw_price(b)
        assert delta["table gates"] <= 2*occurrences*price
        assert delta["stack gates"]+delta["table gates"] <= 5*visits*price
        for name in ("rows", "gates", "controls"):
            assert delta["collection writer "+name] == delta["raw writer "+name]
        assert delta["raw writer rows"] <= visits
        assert delta["raw writer controls"] == delta["stack tags"]
        assert delta["raw writer gates"] == 5*d*delta["stack tags"]
        assert delta["stack gates"]+delta["table gates"]+3*delta["raw writer gates"] <= (
            visits*(5*price+15*d*(6*b+2)))
        storage.totals["subtree checks"] += 1
        return stored, script

    _, script = visit(tree)
    if storage is not None:
        storage.totals["root stored"] += len(tables[-1])
    assert circuit.count == m*12*v
    suffix = bytes([1, 1, 0, 1, 0])+tape
    output, writes = stream.flush(script, suffix)
    assert output == tape+suffix and writes == len(tape)
    return output[:writes], tables


def normalize_script(data, b):
    children, payloads, groups = data
    return ([normalize_script(c, b) for c in children],
            [keys.tag(canonical(b, x)) for x in payloads], groups)


def header_peak(parsed):
    """Predict the tape extent from the independent list parse, before execution."""
    children, payloads, groups = parsed

    def action_peak(xs, level):
        if not level:
            return 0
        # The parent keeps its stop and one mark per later sibling.
        peak = 1
        for later, item in enumerate(reversed(xs)):
            peak = max(later+2, later+1+action_peak(item, level-1), peak)
        return peak

    return max(len(payloads)+1, action_peak(groups, len(children)+1),
               *(header_peak(child) for child in children))


def return_peak(parsed):
    return 2+max(map(return_peak, parsed[0]), default=0)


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
    if storage is not None:
        before = storage.totals.copy()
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
    expected_peak = header_peak(content)
    writer = link.Writer(sorted(edges), s, v, (3*depth).bit_length()+exponent, Counter())
    writer.compile(tree, maps, b, content)
    assert writer.tape == oracle.tape
    direct = link.Writer(sorted(edges), s, v, (3*depth).bit_length()+exponent, Counter())
    counts = Counter()
    linked = Counter()

    def encode(key):
        return frames.output_row(key, keys.tag(key), linked)

    stream.link_from_bits(link, direct, canonical_fields, b, tape+suffix, depth, suffix, counts,
                          encode, frames.raw_row)
    for name in ("rows", "gates", "controls"):
        assert linked[name] == stats["raw writer "+name]
        counts["link writer "+name] = linked[name]
    assert linked["controls"] == counts["script dimensions"]
    assert direct.tape == writer.tape and direct.events == writer.events
    assert direct.stats == writer.stats and direct.circuit.count == writer.circuit.count
    assert direct.clock == writer.clock
    assert counts["header peak sum"] == expected_peak <= (5 << exponent)+1
    assert counts["return peak sum"] == return_peak(content) <= 2*depth
    assert counts["return reads"] == counts["return writes"] == 2*depth
    assert counts["return tests"] == counts["return steps"] == 2*depth
    assert counts["return moves"] == 4*depth
    joins = [node for node in tree if len(node.children) == 2]
    left_rows = sum(len(expected[node.children[0]]) for node in joins)
    assert counts["waiting blocks"] == len(joins) and counts["waiting rows"] == left_rows
    arg_width = 1+s+(m+1)**2+1+2*v+1+len(writer.clock)
    assert counts["waiting writes"] == len(joins)+left_rows*(1+arg_width)
    assert counts["waiting work"] <= (16+2*arg_width)*(depth << exponent)
    assert counts["script nodes"] == 2*depth
    assert counts["script counts"] == depth+stats["raw rows"]
    assert counts["script flags"] == 2*stats["raw rows"]
    nested = sum(len(expected[j]) for node in tree for j in node.children[:1])
    nested += sum(len(expected[node.children[0]])*len(expected[node.children[1]])
                  for node in tree if len(node.children) == 2)
    assert counts["script groups"] == depth+2*nested+stats["raw rows"]
    assert counts["script reads"] == len(tape)
    framing = sum(counts["script "+name] for name in
                  ("nodes", "counts", "dimensions", "groups", "flags"))
    assert counts["script framing"] == framing <= len(tape)
    # At each node the raw list and action list each contribute a stop
    # and one mark per emission. Each nested group adds a mark and a stop.
    headers = 2*(depth+stats["raw rows"]+nested)
    assert counts["header reads"] == counts["header writes"] == counts["header tests"] == headers
    visits = stats["candidate allowance"]
    assert stats["raw rows"] <= visits and nested+len(tables[-1]) <= 2*visits
    assert counts["header moves"] == 2*headers <= 4*depth+12*visits
    assert counts["header moves"]+2*headers <= 8*depth+24*visits <= 32*(depth << exponent)
    scratch = counts["header moves"]+2*headers+counts["return moves"]+4*depth
    assert scratch <= 16*depth+24*visits <= 40*(depth << exponent)
    extra = headers+counts["script carry tests"]+counts["return tests"]
    assert extra <= len(tape)
    assert counts["header reads"]+counts["header writes"] <= 2*len(tape)
    assert counts["script controls"] == framing+extra <= 2*len(tape)
    assert counts["script gates"] <= stats["raw rows"]*frames.raw_price(b)
    counts["script writes"] = len(tape)
    if storage is not None:
        # The description reverses the stack order within each node and
        # replaces all row markers and stops by the unary payload count.
        delta = storage.totals-before
        assert nested == delta["table rows"]
        assert counts["script counts"] == delta["stack markers"]
        assert counts["script dimensions"] == delta["stack tags"]
        assert counts["script payload reads"]+counts["script counts"] == delta["stack reads"]
        for name in ("gates", "tag gates", "length gates", "carry tests"):
            assert counts["script "+name] == delta["stack "+name]
        d = (7*b+1).bit_length()
        arithmetic = delta["stack gates"]+delta["table gates"]+counts["script gates"]
        assert arithmetic <= 6*visits*frames.raw_price(b)
        assert arithmetic+3*linked["gates"] <= visits*(6*frames.raw_price(b)+15*d*(6*b+2))
        counts["script tree checks"] += 1
        storage.totals.update(counts)
    stats.update(counts)
    stats.update(trees=1, nodes=depth, pairs=len(data), inputs=len(bits), temporary=len(tape),
                 program=len(writer.tape), reversed=sum(x > y for x, y in pairs))
    totals["header peak"] = max(totals["header peak"], counts["header peak sum"])
    totals["return peak"] = max(totals["return peak"], counts["return peak sum"])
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
    assert stats["header peak"] == 211 and stats["header moves"] == 17340
    print("Producer", stats)


if __name__ == "__main__":
    main()
