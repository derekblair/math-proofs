"""Native and interval checks for both restores and the second zeroWord."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest import TestCase, main, skipUnless
from unittest.mock import patch

from check_paired_index import Index
from check_zero_finish import (KEYS, ORIGIN, Witness, execute, line, native, program,
                               receipts, restore_request, route, seq, slices)
from check_zero_union import LEFT, RIGHT, START, W, outside, reconcile, recover


@skipUnless(os.environ.get("HASSE_RESTORE_EXE") and os.environ.get("HASSE_ZERO_PAIRS_EXE"),
            "AVX2 restore and pair executables")
class NativeTests(TestCase):
    def setUp(self):
        self.restore = os.environ["HASSE_RESTORE_EXE"]
        self.pairs = os.environ["HASSE_ZERO_PAIRS_EXE"]

    def test_small(self):
        _, _, sample, *_ = seq(program())
        _, zero, restore, again, back, drop, *_ = seq(sample[2])
        for w in (1, 257, 8192, 8193, 16643):
            literal = Witness([])
            literal.stacks.update(pw=[], base=[True]*w, z=[False]*w, one=[])
            self.assertFalse(literal.issue(zero[1]))
            for code in (restore, again, back, drop):
                literal.run(code)
            self.assertEqual(literal.clock, 4*w+5)
            words, rows = [], []
            stop = ORIGIN+literal.clock
            for item in slices(w, ORIGIN, stop, 8193):
                span, a, b = item
                row = native(self.restore, self.pairs, item).encode()
                words.extend(span.words*((b-a)//len(span.words)))
                rows.append(row)
            self.assertEqual(words, literal.codes)
            self.assertEqual(receipts(rows, w)[0], stop)
            heights = tuple(map(int, rows[-1].split()[-4:]))
            self.assertEqual(heights, tuple(len(literal.stacks[k]) for k in KEYS))
            self.assertEqual(literal.stacks["pw"], [True]*w)
            self.assertEqual(literal.stacks["one"], [False]*(w-1))
            self.assertEqual(literal.stacks["z"], [False]*w)

    def test_resume_at_restore(self):
        def run(first, size, stop):
            out = StringIO()
            with redirect_stdout(out):
                execute(self.restore, self.pairs, 2, size, stop, first)
            return out.getvalue().encode("ascii")

        start = ORIGIN+1
        cut, stop = start+8193, start+24582
        with TemporaryDirectory() as tmp:
            saved = Path(tmp)/"prefix"
            prefix = run(None, 8193, cut)
            saved.write_bytes(prefix)
            self.assertEqual(prefix+run(saved, 8193, stop), run(None, 8193, stop))
            self.assertEqual(run(saved, 256, cut), b"")
            rows = (prefix+run(saved, 256, stop)).splitlines(keepends=True)
            end, units = receipts(rows, W)
            self.assertEqual((end, units[0][0], units[1][0]), (stop, 1, stop-start))
            self.assertEqual(saved.read_bytes(), prefix)
            with self.assertRaises(AssertionError):
                run(saved, 8193, cut-1)
            saved.write_bytes(prefix[:-1])
            with self.assertRaises(AssertionError):
                run(saved, 8193, stop)

    def test_restore_faults(self):
        def reject(data):
            proc = subprocess.run([self.restore], input=data, text=True, capture_output=True)
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn("Assertion", proc.stderr)
            self.assertEqual(proc.stdout, "")

        n = 16643
        span = list(route(n+3))[1]
        for fault in (0, 1, 255, 256, 8191, 8192, 16383, 16384, n-4, n-3, n-1):
            reject(restore_request(span, 3, n, fault))
        fields = restore_request(span, 3, n).split()
        for i in range(len(fields)):
            changed = fields.copy()
            changed[i] = str(int(changed[i])+1)
            reject(" ".join(changed))


class ReceiptTests(TestCase):
    def test_whole_or_partial(self):
        w = 97
        stop = ORIGIN+4*w+5
        parts = list(slices(w, ORIGIN, stop, 37))
        rows = [line(s, a, b, s.heights(s.offset(b))).encode() for s,a,b in parts]
        for i in range(1, len(rows)+1):
            cut = receipts(rows[:i], w)[0]
            self.assertEqual(list(slices(w, cut, stop, 37)), parts[i:])
        for bad in ([], rows[1:], rows[::-1], rows*2, rows[:3]+rows[4:],
                    [*rows[:-1], rows[-1][:-1]], [rows[0].replace(b" 5 ", b" 6 "), *rows[1:]],
                    [*rows[:-1], rows[-1][:-3]+b"42\n"]):
            with self.assertRaises(AssertionError):
                receipts(bad, w)
        odd = list(route(w))[3].start+1
        with self.assertRaises(AssertionError):
            list(slices(w, ORIGIN, odd, 37))

    def test_historical_restart(self):
        stream = Path("unused")
        with patch("check_zero_union.combined") as check, redirect_stdout(StringIO()) as out:
            recover(stream, 25)
            check.assert_called_once_with(stream, 25, LEFT, RIGHT, 0, 0, ())
            check.reset_mock()
            recover(stream, 25, 2*W+3, W+1)
            check.assert_called_once_with(stream, 25, LEFT, RIGHT, 2*W+3, W+1, ())
            self.assertTrue(out.getvalue().startswith("Assuming"))
        with patch("check_zero_union.combined") as check:
            for name in ("line", "record"):
                with patch("check_zero_union."+name, return_value="changed"):
                    with self.assertRaises(AssertionError):
                        recover(stream, 25)
            check.assert_not_called()

    def test_first_gap(self):
        pieces = [(39,8,LEFT), (5,0,1), (39,0,W), (5,0,1), (39,8,W),
                  (5,0,1), (39,0,W), (5,0,1), (6,0,1)]
        first = outside(START,RIGHT,pieces)
        second = outside(RIGHT+1, RIGHT+21, [(7,0,20)])
        third = outside(RIGHT+22, RIGHT+42, [(8,0,20)])
        traces = []
        for last in (False, True):
            index = Index()
            index.repeat(START, 7)
            for z, y, n in pieces:
                index.repeat(n, z, y)
            index.repeat(1, 9)
            index.repeat(20, 7)
            if last:
                index.repeat(1, 1)
                index.repeat(20, 8)
            traces.append(index)
        expected = [(2, START+1, sha256(first+second).hexdigest()),
                    (3, START+2, sha256(first+second+third).hexdigest())]
        rows = [first, second, third]
        added, gap, stops = reconcile(rows, expected, LEFT, RIGHT, traces)
        self.assertEqual(added, RIGHT-START)
        self.assertEqual(gap, (RIGHT+1, RIGHT+21))
        self.assertEqual(stops, [(RIGHT+1, 1, sha256(second).hexdigest()),
                                 (RIGHT+2, 2, sha256(second+third).hexdigest())])
        for s in route(W):
            cut = s.end
            for p in (LEFT, LEFT-1):
                added, gap, stops = reconcile(rows, expected, p, cut, traces)
                self.assertEqual(added, 2*p+cut-ORIGIN)
                self.assertEqual(gap[0], ORIGIN-2 if p < LEFT else cut+int(cut == RIGHT))
                self.assertEqual(stops[-1][1], 2+int(cut < RIGHT)+int(p < LEFT))
        for bad in (rows[:2], rows[::-1], rows*2, [first.replace(b"P6", b"P7"), second, third],
                    [first, second, third.replace(b"P8", b"P7")]):
            with self.assertRaises(AssertionError):
                reconcile(bad, expected, LEFT, RIGHT, traces)


if __name__ == "__main__":
    main()
