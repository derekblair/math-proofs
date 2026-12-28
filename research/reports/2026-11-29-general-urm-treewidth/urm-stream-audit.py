"""Branch writers and one-pass register assembly on the description bytes.

The binary tuples represent composition, with bytes at leaves. The stack
is a writer in reverse record order. The reference producer retains lists
to compare with these writers and the separate recursive parser.
"""
from collections import Counter, deque
from itertools import product
from typing import NamedTuple

MARK, STOP = b"\1", b"\0"


def flush(writer, tail=b""):
    """Evaluate right before left, charging only the newly prepended bits."""
    pending, parts, writes = [writer], deque([tail]), 0
    while pending:
        w = pending.pop()
        if isinstance(w, bytes):
            parts.appendleft(w)
            writes += len(w)
        else:
            pending.extend(w)
    return b"".join(parts), writes


class Frame(NamedTuple):
    marks: object = b""
    body: object = b""

    def cat(self, other):
        return Frame((self.marks, other.marks), (self.body, other.body))

    def seal(self):
        return self.marks, STOP, self.body


class Block(NamedTuple):
    stack: object = b""
    raw: Frame = Frame()
    actions: Frame = Frame()

    def merge(self, other):
        return Block((other.stack, self.stack), self.raw.cat(other.raw),
                     self.actions.cat(other.actions))

    def send(self, row, seed):
        return self.merge(Block((MARK, row), Frame(MARK, row), Frame(MARK, seed)))

    def nest(self, group):
        return self.merge(group._replace(actions=Frame(MARK, group.actions.seal())))

    def node(self, children):
        return (bytes([bool(children), len(children) == 2]), *children,
                self.raw.seal(), self.actions.seal())


class HeaderTape:
    """One head at the next free cell, with arbitrary bits on either side."""

    def __init__(self, bottom=b"", scratch=b""):
        self.cells = bytearray(bottom+scratch)
        self.base = self.head = len(bottom)
        self.peak = 0
        self.stats = Counter()

    def push(self, bit):
        if self.head == len(self.cells):
            self.cells.append(bit)
        else:
            self.cells[self.head] = bit
        self.stats["writes"] += 1
        self.head += 1
        self.stats["right"] += 1
        self.peak = max(self.peak, self.head-self.base)

    def pop(self):
        assert self.head > self.base
        self.head -= 1
        self.stats["left"] += 1
        self.stats["reads"] += 1
        return self.cells[self.head]

    def check(self, marks):
        assert self.head == self.base and self.peak <= marks
        assert self.stats == Counter(reads=marks, writes=marks, tests=marks, left=marks, right=marks)


def read_list(pull, field, item, header):
    """Every nested list leaves the head just above its parent's remaining marks."""
    start = header.head
    header.push(False)
    while pull(1, field)[0]:
        header.push(True)
    result = []
    while True:
        more = header.pop()
        header.stats["tests"] += 1
        if not more:
            assert header.head == start
            return result
        result.append(item())


def link_from_bits(api, writer, canonical_fields, b, data, depth, suffix, totals, encode, fetch):
    """Compile a node as soon as its two fields arrive, carrying the
    left child's clock into the right. No graph or schedule is consulted.
    """
    pos, stats, payloads, header = 0, Counter(), Counter(), HeaderTape()
    d, h = (7*b+1).bit_length(), api.keys.key_limit(b).bit_length()

    def pull(n, field=None):
        nonlocal pos
        start = pos
        pos += n
        assert pos <= len(data)
        if field:
            stats[field] += n
        return data[start:pos]

    def row():
        nonlocal pos
        start = pos
        charged = Counter()
        n, m, fixed, pos = fetch(b, data, start, charged)
        k = 2*b+m+(b+3*m)*d
        assert len(fixed) == k and data[start:pos] == MARK*n+STOP+MARK*m+STOP+fixed
        assert charged["reads"] == pos-start and not charged["markers"]
        assert charged["tags"] == n+m+2 and charged["carry tests"] == k+1
        assert charged["controls"] == charged["tags"]+charged["carry tests"]
        assert charged["tag gates"] == 5*d*(n+m)
        assert charged["length gates"] == 5*h*(m+k+1)
        stats["dimensions"] += charged["tags"]
        payloads.update(charged)
        return canonical_fields(b, api.keys.decode_fields(b, n, m, fixed))

    def actions(level):
        if level:
            return read_list(pull, "groups", lambda: actions(level-1), header)
        edge, take = pull(2, "flags")
        code = list(pull(2*writer.v))
        assert edge or not (take or any(code))
        base = [1-edge, *pull(writer.s), *pull(writer.k)]
        return take, api.Source(base, code if edge else None)

    def visit(fuel):
        assert fuel > 0
        arity = {(0, 0): 0, (1, 0): 1, (1, 1): 2}[tuple(pull(2, "nodes"))]
        children = [visit(fuel-1) for _ in range(arity)]
        raw = read_list(pull, "counts", row, header)
        groups = actions(arity+1)
        jobs = []
        for refs, seeds in api.attach(children, groups):
            if refs:
                writer.stats["child groups"] += 1
                writer.stats["empty child groups"] += not seeds
            jobs.extend((refs, take, x) for take, x in seeds)
        rows = []
        for key, (refs, take, x) in zip(reversed(raw), reversed(jobs), strict=True):
            if x.edge is not None and not take:
                x = writer.write("skip", x, x)
            for child in reversed(refs):
                x = writer.write("mul", child, x)
            bits = encode(key)
            i = writer.scan(bits, rows)
            if i == len(rows):
                rows.append((bits, key, x))
            else:
                tag, old, y = rows[i]
                rows[i] = tag, old, writer.write("alt", x, y)
        return rows

    root = visit(depth)
    initial = (api.radix.slots.OFF,)*b, ()
    i = writer.scan(api.keys.tag(initial), root)
    writer.pin(root[i][2] if i < len(root) else writer.off)
    assert data[pos:] == suffix
    framing = sum(stats.values())
    marks = stats["counts"]+stats["groups"]
    header.check(marks)
    assert len(header.cells) == header.peak
    assert framing <= pos and payloads["carry tests"] <= payloads["reads"] <= pos-marks
    totals["script reads"] += pos
    totals["script framing"] += framing
    totals["script payload reads"] += payloads["reads"]
    totals["script controls"] += framing+payloads["carry tests"]+header.stats["tests"]
    totals["script gates"] += payloads["tag gates"]+payloads["length gates"]
    totals["header moves"] += header.stats["left"]+header.stats["right"]
    totals["header peak sum"] += header.peak  # each tree starts with fresh scratch
    for key, amount in header.stats.items():
        totals["header "+key] += amount
    for key in ("tag gates", "length gates", "carry tests"):
        totals["script "+key] += payloads[key]
    for key, amount in stats.items():
        totals["script "+key] += amount


def check_nested():
    """Exercise all three join levels, including empty lists and long unary runs."""
    groups = [g for k in range(3) for g in product(range(3), repeat=k)]
    shapes = [s for k in range(3) for s in product(groups, repeat=k)]
    shapes.append(((), (0,)*1024, (1024, 0), ()))
    cases = largest = 0
    for shape in shapes:
        expected = [[bytes((i+j+k) % 2 for k in range(n)) for j, n in enumerate(group)]
                    for i, group in enumerate(shape)]
        wire = MARK*len(shape)+STOP
        # At child i the parent retains its stop and its later siblings.
        peak = len(shape)+1
        for i, group in enumerate(expected):
            wire += MARK*len(group)+STOP+b"".join(MARK*len(xs)+STOP+xs for xs in group)
            peak = max(peak, len(shape)-i+len(group)+1)
            for j, xs in enumerate(group):
                peak = max(peak, len(shape)-i+len(group)-j+len(xs)+1)
        largest = max(largest, peak)
        marks = 1+len(shape)+sum(1+len(g)+sum(n+1 for n in g) for g in shape)
        assert marks+sum(map(sum, shape)) == len(wire)
        for length in range(6):
            for suffix in product(range(2), repeat=length):
                bits = iter(wire+bytes(suffix))
                bottom = bytes(suffix) or STOP
                scratch = MARK+bottom[::-1]+STOP
                header = HeaderTape(bottom, scratch)

                def pull(n, field):
                    assert n == 1 and field == "groups"
                    return bytes([next(bits)])

                def read(level):
                    if level:
                        return read_list(pull, "groups", lambda: read(level-1), header)
                    return next(bits)

                assert read(3) == [[list(xs) for xs in g] for g in expected]
                assert tuple(bits) == suffix
                header.check(marks)
                assert header.peak == peak
                assert header.cells[:header.head] == bottom
                assert header.cells[header.head+peak:] == scratch[peak:]
                cases += 1
    assert cases == 11592
    print("Nested header and suffix cases", cases, "peak live cells", largest)


def main():
    check_nested()
    # Different shapes, empty groups, repeated keys, and arbitrary tails.
    cases = 0
    for sizes in product(range(4), repeat=3):
        block = Block()
        records, actions = [], []
        for j, size in enumerate(sizes):
            g = Block()
            seeds = []
            for i in range(size):
                raw = MARK*(i % 2)+STOP+STOP
                seed = bytes((j % 2, i % 2))
                records.append(raw)
                seeds.append(seed)
                g = g.send(raw, seed)
            block = block.nest(g)
            actions.append(MARK*size+STOP+b"".join(seeds))
        stack = b"".join(MARK+r for r in reversed(records))
        script = MARK*len(records)+STOP+b"".join(records)+MARK*3+STOP+b"".join(actions)
        for length in range(6):
            for bits in product(range(2), repeat=length):
                tail = bytes(bits)
                assert flush(block.stack, STOP+tail) == (stack+STOP+tail, len(stack))
                writer = block.raw.seal(), block.actions.seal()
                assert flush(writer, tail) == (script+tail, len(script))
                cases += 1
    assert cases == 4032
    print("Paired writer and suffix cases", cases)


if __name__ == "__main__":
    main()
