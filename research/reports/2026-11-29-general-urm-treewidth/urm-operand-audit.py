"""Replay the waiting operands on one tape with interleaved markers.

The direct linker consumes the operands recovered from this tape. The
older unary-header stack runs alongside it for comparison and reports
its original charges to the trial audit. We meter the two separately.
"""
from collections import Counter, deque
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("trial", Path(__file__).with_name("urm-trial-audit.py"))
trial = module_from_spec(spec)
spec.loader.exec_module(trial)
stream = trial.producer.stream


class OperandTape(stream.HeaderTape):
    """Write a stop, then a fixed word and a one for each input row."""

    def put(self, words):
        self.push(0)
        for word in words:
            self.stats["input tests"] += 1
            for bit in word:
                self.push(bit)
            self.push(1)
        self.stats["input tests"] += 1

    def take(self, width):
        rows = deque()
        while True:
            self.stats["marker tests"] += 1
            if not self.pop():
                return list(rows)
            word = deque()
            for _ in range(width):
                word.appendleft(self.pop())
            rows.appendleft(bytes(word))

    def check(self, blocks, rows, width):
        assert self.head == self.base
        marks = blocks+rows
        size = marks+width*rows
        assert self.stats == Counter(reads=size, writes=size, left=size, right=size,
                                     **{"input tests": marks, "marker tests": marks})
        work = sum(self.stats.values())
        assert work == 4*size+2*marks <= 2*(2*size+6*marks)
        return work


def nested():
    """Test zero-width rows, nested saves and reuse of released cells."""
    tails = [bytes(xs) for n in range(3) for xs in product(range(2), repeat=n)]
    dirty = [b"", b"\1\0\0", b"\1\0"*8]
    cases = 0
    for width in range(3):
        words = [bytes(xs) for xs in product(range(2), repeat=width)]
        blocks = [list(xs) for n in range(3) for xs in product(words, repeat=n)]
        for outer, inner, bottom, free in product(blocks, blocks, tails, dirty):
            tape = OperandTape(bottom, free)
            expected = bottom+free
            peak = 0
            count = 0

            def put(xs):
                nonlocal expected, peak, count
                packet = b"\0"+b"".join(x+b"\1" for x in xs)
                h = tape.head
                expected = expected[:h]+packet+expected[h+len(packet):]
                tape.put(iter(xs))
                assert tape.cells == expected and tape.head == h+len(packet)
                peak = max(peak, h+len(packet)-len(bottom))
                count += len(xs)

            def take(xs):
                before, h = tape.stats["marker tests"], tape.head
                assert tape.take(width) == xs
                # A first stop at the right iteration, even for empty words.
                assert tape.stats["marker tests"]-before == len(xs)+1
                assert tape.cells == expected and tape.head == h-1-len(xs)*(width+1)

            put(outer)
            put(inner)
            take(inner)
            put(outer)
            take(outer)
            take(outer)
            tape.check(3, count, width)
            assert tape.peak == peak and len(tape.cells) == len(bottom)+max(len(free), peak)
            cases += 1
    assert cases == 10479
    print("Nested operand cases", cases)


class Waiting(stream.Waiting):
    def __init__(self, api, writer):
        super().__init__(api, writer)
        self.tape = OperandTape()

    def encode(self, ref):
        word = bytearray(ref.base)
        for field, width in ((ref.edge, self.edge), (ref.reg, self.reg)):
            word.append(field is not None)
            word.extend(bytes(width) if field is None else field)
        assert len(word) == self.width
        return word

    def decode(self, word):
        i = self.base
        j = i+1+self.edge
        base = list(word[:i])
        edge = list(word[i+1:j]) if word[i] else None
        reg = list(word[j+1:]) if word[j] else None
        return self.source(base, edge, reg)

    def append(self, rows):
        self.tape.put(self.encode(ref) for _, _, ref in rows)
        super().append(rows)

    def pop(self):
        rows = [(b"", None, self.decode(word)) for word in self.tape.take(self.width)]
        assert rows == super().pop()
        return rows


def predicted_peak(node, width):
    """Use the outer join groups of the separate parse to count left rows."""
    children, _, groups = node
    if not children:
        return 0
    left = predicted_peak(children[0], width)
    if len(children) == 1:
        return left
    block = 1+(1+width)*len(groups)
    return max(left, block+predicted_peak(children[1], width))


def replay():
    run = trial.replay
    link = stream.link_from_bits
    results = {}

    def order(lex):
        stats = Counter()

        def check(api, writer, canonical, b, data, depth, suffix, totals, encode, fetch):
            parsed, used, rest = api.parse(data, depth, b, writer.v, writer.s, writer.m)
            assert rest == suffix
            saved = Waiting(api, writer)
            expected = predicted_peak(parsed, saved.width)
            with patch.object(stream, "Waiting", lambda *_: saved):
                link(api, writer, canonical, b, data, depth, suffix, totals, encode, fetch)
            tape = saved.tape
            assert len(tape.cells) == tape.peak == expected
            blocks, rows = totals["waiting blocks"], totals["waiting rows"]
            work = tape.check(blocks, rows, saved.width)
            assert work <= 2*totals["waiting work"]
            stats.update(tape.stats)
            stats.update(trees=1, nodes=depth, description=used, blocks=blocks, rows=rows,
                         work=work, reference=totals["waiting work"])
            stats["peak"] = max(stats["peak"], tape.peak)

        with patch.object(stream, "link_from_bits", check):
            old = run(lex)
        assert (stats["trees"], stats["nodes"], stats["description"]) == (13, 129, 152043)
        assert (stats["blocks"], stats["rows"], stats["writes"]) == (4, 21, 11785)
        assert stats["reference"] == old["waiting work"] == 23720
        assert stats["work"] == 47190
        results["Array" if lex else "Gap"] = stats
        return old

    # Reuse both orderings and the trial audit's program, clock and event checks.
    with patch.object(trial, "replay", order), redirect_stdout(StringIO()):
        trial.main()
    assert results["Array"] == results["Gap"]
    for name, stats in results.items():
        print(name, "operand tape", stats)


if __name__ == "__main__":
    nested()
    replay()
