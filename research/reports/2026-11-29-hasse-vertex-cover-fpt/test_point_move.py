"""Checks for the two zero transfers starting at the first gap after zeroWord."""
from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest import TestCase, main, skipUnless
from unittest.mock import patch

from check_paired_index import Index
from check_point_move import (START, W, advance, execute, heights, instructions,
                              receipts, record, request, word_at)
from check_step_witness import Witness
from check_zero_union import LEFT, RIGHT, outside, reconcile, trim_point


@skipUnless(os.environ.get("HASSE_RESTORE_EXE"), "AVX2 move executable")
class NativeTests(TestCase):
    def setUp(self):
        self.exe = Path(os.environ["HASSE_RESTORE_EXE"])

    def test_literal(self):
        point, tests = instructions()[-2:]
        for width in (1, 255, 256, 257, 8191, 8192, 8193, 16643):
            m = Witness([])
            m.stacks.update(point=[True]*49, z=[False]*width)
            self.assertTrue(m.issue(point))
            for test in tests:
                while m.issue(test):
                    pass
            self.assertEqual(m.stacks["point"], [True]*48)
            self.assertEqual(m.stacks["save"], [True])
            self.assertEqual(m.stacks["a"], [False]*width)
            stop = 2*width+3
            rows = [record(0, 1, 39, (width, 0, 0)),
                    *advance(self.exe, width, 1, (width, 0, 0), stop, 8193)]
            self.assertEqual(receipts([r.encode() for r in rows], width)[0], stop)
            words = []
            for row in rows:
                lo, hi, word = map(int, row.split()[1:4])
                words.extend([word]*(hi-lo))
            self.assertEqual(m.codes, words)

    def test_prefix(self):
        def run(n, prefix=None):
            out = StringIO()
            with redirect_stdout(out), patch("check_point_move.enter", return_value=(W,0,0)):
                execute(self.exe, START+n, 8193, prefix)
            return out.getvalue().encode("ascii")

        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"prefix"
            data = run(8194)
            path.write_bytes(data)
            self.assertEqual(data+run(20000, path), run(20000))
            self.assertEqual(run(8194, path), b"")
            self.assertEqual(path.read_bytes(), data)
            with self.assertRaises(AssertionError):
                run(8193, path)
            path.write_bytes(data[:-1])
            with self.assertRaises(AssertionError):
                run(8194, path)

    def test_reject_faults(self):
        n = 16643
        for i in (0, 1):
            state = (n, 3, 0) if not i else (0, n, 3)
            for fault in (0, 255, 256, 8191, 8192, 16383, 16384, n-3, n-1):
                data = request(n+3, i, state, n, fault)
                proc = subprocess.run([self.exe, "--zeros"], input=data, capture_output=True, text=True)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("Assertion", proc.stderr)
                self.assertFalse(proc.stdout)
        data = request(n, 0, (n, 0, 0), n)
        for flags in ([], ["--typo"]):
            proc = subprocess.run([self.exe, *flags], input=data, capture_output=True, text=True)
            self.assertNotEqual(proc.returncode, 0)

    def test_corrupt_return(self):
        with patch("subprocess.check_output", return_value="7 33 6 3"):
            with self.assertRaises(AssertionError):
                list(advance(self.exe, 10, 1, (10,0,0), 8, 7))


class GapTests(TestCase):
    def test_receipts(self):
        w = 12
        cuts = (0, 1, 13, 14, 26, 27)
        rows = [record(a, b, word_at(w, a), heights(w, b)).encode()
                for a, b in zip(cuts, cuts[1:])]
        for i in range(1, len(rows)+1):
            self.assertEqual(receipts(rows[:i], w)[0], cuts[i])
        for bad in ([], rows[1:], rows*2, rows[:-1]+[rows[-1][:-1]],
                    [rows[0].replace(b" 39 ", b" 33 ")], [rows[0], rows[2]],
                    [*rows[:2], record(13, 26, 5, heights(w, 26)).encode()],
                    [rows[0], record(1, 14, 33, heights(w, 14)).encode()],
                    [*rows[:3], record(14, 26, 33, (1,0,11)).encode()]):
            with self.assertRaises(AssertionError):
                receipts(bad, w)

    def test_trim(self):
        pieces = [(39,0,1), (33,0,W), (5,0,1), (33,0,W), (5,0,1),
                  (199,0,1), (168,0,W-1), (5,0,1)] + [(33,0,W-1), (39,0,1), (5,0,1)]*2
        index = Index()
        index.repeat(START, 7)
        for word, _, n in pieces:
            index.repeat(n, word)
        line = outside(START, index.steps, pieces)
        for count in (1, 2, W, W+1, W+2, W+3, 2*W+2, 2*W+3):
            trimmed = trim_point(line, count, [index])
            self.assertEqual(int(trimmed.split()[0]), START+count)
            self.assertTrue(trimmed.split()[3].startswith(f"P{index.word(START+count)},".encode()))
        for count in (0, 2*W+4):
            with self.assertRaises(AssertionError):
                trim_point(line, count, [index])
        with self.assertRaises(AssertionError):
            trim_point(line.replace(b"P199", b"P168"), 2, [index])
        with self.assertRaises(AssertionError):
            reconcile([], [], LEFT-1, RIGHT, [], 2)


if __name__ == "__main__":
    main()
