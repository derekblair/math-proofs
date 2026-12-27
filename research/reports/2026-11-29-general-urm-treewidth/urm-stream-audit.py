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


def link_from_bits(api, writer, canonical, b, data, depth, suffix, totals, encode):
    """Compile a node as soon as its two fields arrive, carrying the
    left child's clock into the right. No graph or schedule is consulted.
    """
    pos, stats = 0, Counter()

    def pull(n, field=None):
        nonlocal pos
        start = pos
        pos += n
        assert pos <= len(data)
        if field:
            stats[field] += n
        return data[start:pos]

    def unary(field):
        count = 0
        while pull(1, field)[0]:
            count += 1
        return count

    def row():
        start = pos
        n, m = unary("dimensions"), unary("dimensions")
        width = max(7*b+1, b+n+m+1).bit_length()
        pull(2*b+m+(b+3*m)*width)
        return canonical(b, data[start:pos])

    def actions(level):
        if level:
            return [actions(level-1) for _ in range(unary("groups"))]
        edge, take = pull(2, "flags")
        code = list(pull(2*writer.v))
        assert edge or not (take or any(code))
        base = [1-edge, *pull(writer.s), *pull(writer.k)]
        return take, api.Source(base, code if edge else None)

    def visit(fuel):
        assert fuel > 0
        arity = {(0, 0): 0, (1, 0): 1, (1, 1): 2}[tuple(pull(2, "nodes"))]
        children = [visit(fuel-1) for _ in range(arity)]
        raw = [row() for _ in range(unary("counts"))]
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
    assert sum(stats.values()) <= pos
    totals["script reads"] += pos
    totals["script controls"] += sum(stats.values())
    for key, amount in stats.items():
        totals["script "+key] += amount


def main():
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
