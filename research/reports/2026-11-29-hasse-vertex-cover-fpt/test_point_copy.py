"""Fork the low one to two stacks, then restore both words."""
from collections import Counter
import os
import subprocess
from unittest import TestCase, skipUnless
from unittest.mock import patch

from check_live_dispatch import CopyLive
from check_paired_index import Index
from check_paired_tape import Tapes
from check_point_copy import (KEYS, START, W, advance, check, instructions,
                              receipts, record, segment, shape)
import check_point_move as move
from check_step_witness import Witness
from check_zero_union import outside, trim_point


@skipUnless(os.environ.get("HASSE_RESTORE_EXE"), "AVX2 restore executable")
class ForkTests(TestCase):
    def issue(self, data):
        return subprocess.run([os.environ["HASSE_RESTORE_EXE"], "--fork-zeros"],
                              text=True, input=" ".join(map(str, data)), capture_output=True)

    def reject(self, data):
        proc = self.issue(data)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("Assertion", proc.stderr)
        self.assertFalse(proc.stdout)

    def test_copy(self):
        n = 3*65536*8192 + 8192 + 259
        request = [n+4, n, n+1, 3, 3, 0, 1, 2, 0, 1, 168, -1]
        proc = self.issue(request)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stdout, f"{n} 168 1 {n+3} {n+3}\n")
        for fault in (0, 255, 256, 8191, 8192, 65536*8192, n-4, n-3, n-1):
            self.reject([*request[:-1], fault])

    def test_reject(self):
        data = [17, 13, 13, 4, 4, 0, 1, 2, 0, 1, 168, -1]
        for i in range(len(data)):
            bad = data.copy()
            bad[i] += 1
            self.reject(bad)


def machine(w):
    return Tapes({"one": [(1, 1)]+([(0, w-1)] if w > 1 else [])})


def rows(w):
    pos = 0
    while pos < 3*(w+1):
        word, n = segment(w, pos)
        end = pos+min(n, 7)
        heights = [sum(k for _, k in t) for t in shape(w, end)]
        yield record(pos, end, word, heights).encode()
        pos = end


@skipUnless(os.environ.get("HASSE_RESTORE_EXE"), "AVX2 restore executable")
class NativeTests(TestCase):
    def run_copy(self, w, prefix=None):
        m = machine(w)
        result = [s.encode() for s in advance(os.environ["HASSE_RESTORE_EXE"], m, w,
                                             3*(w+1), 8193, prefix)]
        check(m, w, 3*(w+1))
        return result

    def test_literal(self):
        for w in (1, 2, 256, 257, 8192, 8193, 8194, 16644):
            m = Witness([])
            m.stacks["one"] = [False]*(w-1)+[True]
            for test in instructions():
                while m.issue(test):
                    pass
            self.assertEqual([m.stacks[k] for k in KEYS],
                             [[False]*(w-1)+[True], [], [], [False]*(w-1)+[True]])
            data = self.run_copy(w)
            length, units = receipts(data, w)
            self.assertEqual((length, units[-1]), (3*(w+1), 6))
            codes = []
            for line in data:
                a, b, word = map(int, line.split()[1:4])
                codes.extend([word]*(b-a))
            self.assertEqual(m.codes, codes)

    def test_prefix(self):
        w = 8222
        data = self.run_copy(w)
        for i in range(1, len(data)+1):
            self.assertEqual(self.run_copy(w, data[:i]), data[i:])
        for bad in ([], data[1:], [data[0][:-1]], data+data, data[::-1],
                    [data[0].replace(b"199", b"168")], [*data[:3], data[4]]):
            with patch("subprocess.check_output") as invoke, self.assertRaises(AssertionError):
                self.run_copy(w, bad)
            invoke.assert_not_called()

    def test_wrong_return(self):
        # The source and first destination are correct. Damage only the second.
        with patch("subprocess.check_output", return_value="9 168 0 10 9"), self.assertRaises(AssertionError):
            self.run_copy(10)


class CallerTests(TestCase):
    def test_live(self):
        w = 23
        cuts = [0, 1, w+1, w+2, 2*w+2, 2*w+3]
        logs = [move.record(a, b, move.word_at(w, a), move.heights(w, b)).encode()
                for a, b in zip(cuts, cuts[1:])]
        initial = {"z": [(0, w)], "point": [(1, 49)], "one": [(1, 1), (0, w-1)]}
        data = list(rows(w))

        def caller(prefix):
            m = CopyLive(initial, Counter({9: move.START}), None, None, logs, prefix, width=w)
            point, moves = move.instructions()[-2:]
            self.assertTrue(m.issue(point))
            for test in moves:
                m.loop(test, (".nop",))
            return m

        for i in range(1, len(data)+1):
            m = caller(data[:i])
            for test in instructions():
                m.loop(test, (".nop",))
            self.assertFalse(m.pending or m.copy_rows)
            self.assertEqual(m.clock(), move.START+2*w+3+3*(w+1))
            check(m, w, 3*(w+1))
        m = caller(data)
        m.issue(instructions()[0])
        m.s["aux"] = [(0, 1)]
        with self.assertRaises(AssertionError):
            m.issue(instructions()[0], w-1)
        with self.assertRaises(AssertionError):
            CopyLive(initial, Counter(), None, None, logs[:-1], data, width=w)

    def test_bad_fields(self):
        data = list(rows(23))
        for index in range(1, 8):
            altered = data.copy()
            fields = altered[1].split()
            fields[index] = str(1+int(fields[index])).encode()
            altered[1] = b" ".join(fields)+b"\n"
            with self.assertRaises(AssertionError):
                receipts(altered, 23)

    def test_trim(self):
        pieces = [(39,0,1), (33,0,W), (5,0,1), (33,0,W), (5,0,1),
                  (199,0,1), (168,0,W-1), (5,0,1)] + [(33,0,W-1), (39,0,1), (5,0,1)]*2
        index = Index()
        index.repeat(move.START, 7)
        for word, _, n in pieces:
            index.repeat(n, word)
        line = outside(move.START, index.steps, pieces)
        full = 3*(W+1)
        for count in (1, W, W+1, 2*W, 2*W+1, 2*W+2, full-1):
            tail = trim_point(line, 2*W+3, [index], count)
            self.assertEqual(int(tail.split()[0]), START+count)
            self.assertTrue(tail.split()[3].startswith(f"P{index.word(START+count)},".encode()))
        self.assertIsNone(trim_point(line, 2*W+3, [index], full))
        for point, copy in ((2*W+2, 1), (2*W+3, full+1), (2*W+3, -1)):
            with self.assertRaises(AssertionError):
                trim_point(line, point, [index], copy)
