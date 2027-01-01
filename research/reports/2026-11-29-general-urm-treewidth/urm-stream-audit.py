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


def traverse(marker, close, tape, saved):
    """Run until the root stop. Only the tags select where to return."""
    def push(first, second):
        tape.push(second)
        tape.push(first)

    push(0, 0)
    down = True
    steps = 0
    while True:
        steps += 1
        if down:
            tag = marker()
            if tag == MARK+STOP:
                push(0, 1)
            elif tag == MARK+MARK:
                push(1, 0)
            else:
                assert tag == STOP+STOP
                result = close([])
                down = False
        else:
            tag = tape.pop(), tape.pop()
            tape.stats["tests"] += 2
            if tag == (0, 0):
                return result, steps
            if tag == (0, 1):
                result = close([result])
            elif tag == (1, 0):
                saved.append(result)
                push(1, 1)
                down = True
            else:
                assert tag == (1, 1)
                result = close([saved.pop(), result])


class Waiting:
    """One stack for the delayed operands. Keys never reach this tape."""

    def __init__(self, api, writer):
        self.source = api.Source
        self.base = 1+writer.s+writer.k
        self.edge = 2*writer.v
        self.reg = len(writer.clock)
        self.width = self.base+1+self.edge+1+self.reg
        self.stack = bytearray()
        self.header = HeaderTape()
        self.stats = Counter()

    def append(self, rows):
        block = bytearray(MARK*len(rows)+STOP)
        for _, _, ref in rows:
            assert len(ref.base) == self.base
            block.extend(ref.base)
            for word, size in ((ref.edge, self.edge), (ref.reg, self.reg)):
                block.append(word is not None)
                block.extend([0]*size if word is None else word)
        assert len(block) == len(rows)*(1+self.width)+1
        self.stack.extend(reversed(block))
        self.stats["writes"] += len(block)
        self.stats["rows"] += len(rows)
        self.stats["blocks"] += 1

    def pop(self):
        def pull(n, field=None):
            self.stats["reads"] += n
            return [self.stack.pop() for _ in range(n)]

        def operand():
            base = pull(self.base)
            use_edge, edge = pull(1)[0], pull(self.edge)
            use_reg, reg = pull(1)[0], pull(self.reg)
            return b"", None, self.source(base, edge if use_edge else None, reg if use_reg else None)

        return read_list(pull, None, operand, self.header)

    def check(self, totals):
        assert not self.stack and self.stats["writes"] == self.stats["reads"]
        header = self.stats["rows"]+self.stats["blocks"]
        self.header.check(header)
        assert self.stats["writes"] == header+self.stats["rows"]*self.width
        self.stats["scratch transfers"] = self.header.stats["reads"]+self.header.stats["writes"]
        self.stats["moves"] = self.header.stats["left"]+self.header.stats["right"]
        self.stats["tests"] = header+self.header.stats["tests"]
        self.stats["work"] = sum(self.stats[k] for k in
                                 ("reads", "writes", "scratch transfers", "moves", "tests"))
        assert self.stats["work"] == 2*self.stats["writes"]+6*header
        totals.update({"waiting "+k: v for k, v in self.stats.items()})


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

    def close(children):
        raw = read_list(pull, "counts", row, header)
        groups = actions(len(children)+1)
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

    returns, saved = HeaderTape(), Waiting(api, writer)
    root, steps = traverse(lambda: pull(2, "nodes"), close, returns, saved)
    saved.check(totals)
    assert steps == 2*depth == stats["nodes"]
    returns.check(steps)
    assert len(returns.cells) == returns.peak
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
    totals["script controls"] += framing+payloads["carry tests"]+header.stats["tests"]+returns.stats["tests"]
    totals["script gates"] += payloads["tag gates"]+payloads["length gates"]
    totals["header moves"] += header.stats["left"]+header.stats["right"]
    totals["header peak sum"] += header.peak  # each tree starts with fresh scratch
    for key, amount in header.stats.items():
        totals["header "+key] += amount
    totals["return moves"] += returns.stats["left"]+returns.stats["right"]
    totals["return peak sum"] += returns.peak
    totals["return steps"] += steps
    for key, amount in returns.stats.items():
        totals["return "+key] += amount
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


def check_returns():
    """Compare with plane trees, including the exact contents left behind."""
    def wire(tree):
        return bytes((bool(tree), len(tree) == 2))+b"".join(map(wire, tree))

    def height(tree):
        return 1+max(map(height, tree), default=0)

    def residue(tree, free):
        if not tree:
            return free
        left = residue(tree[0], free[2:])
        if len(tree) == 1:
            return MARK+STOP+left
        return MARK+MARK+residue(tree[1], left)

    trees = {1: [()]}
    for size in range(2, 9):
        trees[size] = [(c,) for c in trees[size-1]]
        for i in range(1, size-1):
            trees[size].extend(product(trees[i], trees[size-1-i]))
    cases = 0
    for size, shapes in trees.items():
        for tree in shapes:
            bits = wire(tree)
            for length in range(6):
                for suffix in product(range(2), repeat=length):
                    rest = bytes(suffix)
                    bottom, free = STOP+rest, rest[::-1]+MARK
                    tape = HeaderTape(bottom, free)
                    saved = [rest]
                    stream = iter(bits+rest)
                    out, steps = traverse(lambda: bytes((next(stream), next(stream))), tuple, tape, saved)
                    assert out == tree and tuple(stream) == suffix and saved == [rest]
                    assert steps == 2*size == len(bits)
                    tape.check(steps)
                    assert tape.peak == 2*height(tree)
                    assert len(tape.cells) == len(bottom)+max(len(free), tape.peak)
                    assert tape.cells == bottom+STOP+STOP+residue(tree, free[2:])
                    cases += 1
    assert cases == 216*63
    # Beyond Python's recursion limit. The long child can come first or last.
    leaf, unary, join = STOP+STOP, MARK+STOP, MARK+MARK
    for bits, depth in [(unary*4096+leaf, 4097), (join*2048+leaf*2049, 2049),
                        ((join+leaf)*2048+leaf, 2049)]:
        stream = iter(bits)
        tape, saved = HeaderTape(), []
        size, steps = traverse(lambda: bytes((next(stream), next(stream))),
                               lambda children: 1+sum(children), tape, saved)
        assert not saved and not list(stream) and steps == 2*size == len(bits)
        assert tape.peak == 2*depth
        tape.check(steps)
    print("Return tape and suffix cases", cases, "plus three 4097-node trees")


def check_waiting():
    from types import SimpleNamespace
    api = SimpleNamespace(Source=lambda *fields: fields)
    writer = SimpleNamespace(s=2, k=2, v=1, clock=[0]*3)
    refs = [SimpleNamespace(base=[1, 0, 1, 0, 1], edge=e, reg=r)
            for e, r in product((None, [1, 0]), (None, [0, 0, 0], [1, 1, 0]))]
    cases = 0
    for lengths in product(range(4), repeat=3):
        tape = Waiting(api, writer)
        expected = []
        for i, n in enumerate(lengths):
            rows = [(object(), object(), refs[(j+2*i) % len(refs)]) for j in range(n)]
            tape.append(rows)
            expected.append((tape.stack[:], [(x.base, x.edge, x.reg) for _, _, x in rows]))
        while expected:
            snapshot, args = expected.pop()
            assert tape.stack == snapshot
            assert [ref for _, _, ref in tape.pop()] == args
        tape.check(Counter())
        cases += 1
    print("Nested operand stacks", cases)


def main():
    check_waiting()
    check_returns()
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
