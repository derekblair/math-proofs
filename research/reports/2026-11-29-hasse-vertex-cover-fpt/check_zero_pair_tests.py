"""Small reference, fault and restart checks for the zeroWord continuation."""
from hashlib import sha256
import os
import subprocess
from unittest import TestCase, main, skipUnless

from check_paired_index import Index
from check_zero_pairs import (LEFT, PAST, RIGHT, START, W, WORDS, receipts,
                              reconcile, record, request, run, state)
from check_zero_prefix import Witness, loop


@skipUnless(os.environ.get("HASSE_ZERO_PAIRS_EXE"), "AVX2 zeroWord executable")
class NativeTests(TestCase):
    def setUp(self):
        self.exe = os.environ["HASSE_ZERO_PAIRS_EXE"]

    def test_literal(self):
        _, test, step = loop()[-1]
        for width in (1, 257, 8192, 8193, 16643):
            m = Witness([])
            m.stacks.update(pw=[True]*width, base=[], z=[])
            start = 0
            for stop in sorted({i for i in (1, 255, 256, 257, 8191, 8192, 8193, width)
                                if i <= width}):
                for _ in range(start, stop):
                    self.assertTrue(m.issue(test))
                    m.run(step)
                steps, transfer, push, pc, *heights = run(self.exe, width, start, stop-start)
                self.assertEqual(steps, m.clock-2*start)
                self.assertEqual(m.codes[2*start:], [transfer, push]*(stop-start))
                self.assertEqual(pc, 0)
                self.assertEqual(heights, [len(m.stacks[k]) for k in ("pw", "base", "z")])
                start = stop
            self.assertEqual(m.stacks["base"], [True]*width)
            self.assertEqual(m.stacks["z"], [False]*width)

    def reject(self, data):
        proc = subprocess.run([self.exe], input=data, text=True, capture_output=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("Assertion", proc.stderr)
        self.assertEqual(proc.stdout, "")

    def test_faults(self):
        n = 2*8192+259
        run(self.exe, n+3, 3, n)
        for tape in (0, 2):
            for bit in (0, 1, 255, 256, 8191, 8192, 16383, 16384, n-4, n-3, n-1):
                self.reject(request(n+3, 3, n, tape, bit))

    def test_changed_request(self):
        data = request(37, 5, 32).split()
        for i in range(len(data)):
            bad = data.copy()
            bad[i] = str(int(bad[i])+1)
            self.reject(" ".join(bad))


class ReceiptTests(TestCase):
    def test_resume(self):
        rows = []
        done = 0
        for count in (8193, 1024, 16384, 7):
            result = 2*count, *WORDS, *state(W, PAST+done+count)
            rows.append(record(done, result).encode())
            done += count
        self.assertEqual(receipts(rows, done), (done, 3, 4, 8))
        self.assertEqual(receipts(rows[:-1], done, partial=True)[0], done-7)
        for bad in ([], rows[:-1], rows[1:], rows*2, rows[::-1], [*rows, rows[-1]],
                    [*rows[:-1], rows[-1][:-1]],
                    [rows[0].replace(b"39 8", b"8 39"), *rows[1:]],
                    [rows[0][:-3]+b"00\n", *rows[1:]]):
            with self.assertRaises(AssertionError):
                receipts(bad, done)

    def test_ordered_cuts(self):
        # Synthetic two-stop stream with the actual first alternating block.
        tail = RIGHT-START-2*LEFT
        first = f"{START} {RIGHT} outside P39,8,{LEFT} P5,0,{tail}\n".encode()
        second = f"{RIGHT+1} {RIGHT+3} outside P6,0,2\n".encode()
        traces = []
        for extra in (1, 4):
            index = Index()
            index.repeat(START, 1)
            index.repeat(LEFT, *WORDS)
            index.repeat(tail, 5)
            index.repeat(extra, 6)
            traces.append(index)
        expected = [(1, START+1, sha256(first).hexdigest()),
                    (2, START+2, sha256(first+second).hexdigest())]
        for n in (1, 2**46, LEFT):
            stops = reconcile([first, second], expected, n, traces)
            cut = START+2*n
            block = f"P39,8,{LEFT-n} " if n < LEFT else ""
            rest = f"{cut} {RIGHT} outside {block}P5,0,{tail}\n".encode()
            self.assertEqual(stops, [(1+cut, 1, sha256(rest).hexdigest()),
                                     (2+cut, 2, sha256(rest+second).hexdigest())])
        for bad in ([first], [second, first], [first, second, second],
                    [first.replace(b"P5", b"P7"), second], [first, second[:-1]]):
            with self.assertRaises(AssertionError):
                reconcile(bad, expected, 1, traces)


if __name__ == "__main__":
    main()
