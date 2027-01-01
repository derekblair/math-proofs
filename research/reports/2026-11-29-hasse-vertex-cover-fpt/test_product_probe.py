"""Validate both directions of the first product and its serial tape handoff."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from check_affine import START, band, seed
from check_affine_focus import seek
from check_div_gaps import state
from check_live_dispatch import NativeProbe, transfer
from check_product_probe import (ENTRY, FIRST, PROBES, Product, expected, interval,
                                 receipts, shape)
from check_scan_replay import row_start


class ProductTests(TestCase):
    def test_all_absolute_cuts(self):
        # Calculate the row directly instead of advancing from the previous probe.
        for p in PROBES:
            a, b, i, scan, base = interval(p)
            pc, initial, _ = band(False, START, row_start(FIRST, i), 0, True)
            for j in range(57):
                pos = a+(b-a)*j//56
                _, tapes, spare = seek(False, pc, initial, pos-ENTRY-i*FIRST.stride-1)
                self.assertFalse(spare)
                self.assertEqual(tuple(state(tapes)), shape(i, scan, pos-base))
            self.assertEqual(FIRST.word(a-ENTRY), 793)
            self.assertEqual(FIRST.word(b-ENTRY-1), 793)

    def test_logs(self):
        with TemporaryDirectory() as tmp:
            paths = []
            for p in PROBES:
                path = Path(tmp)/str(p)
                lines = list(expected(p))
                paths.append(path)
                for wrong in ([], lines[1:], lines+lines[:1], lines[::-1],
                              [lines[0].replace("Product", "Division"), *lines[1:]],
                              [lines[0][:-2]+"1\n", *lines[1:]]):
                    path.write_text("".join(wrong))
                    with self.assertRaises(AssertionError):
                        receipts(paths)
                path.write_text("".join(lines))
                trial = Product(receipts(paths))
                self.assertEqual(trial.run(ENTRY, FIRST, transfer), 2)
                self.assertTrue(trial.done)
                with self.assertRaises(AssertionError):
                    trial.run(ENTRY, FIRST, transfer)
            for wrong in ([], paths[::-1], paths[1:], paths*2):
                with self.assertRaises(AssertionError):
                    receipts(wrong)
            with self.assertRaises(AssertionError):
                Product(receipts(paths)).run(ENTRY+1, FIRST, transfer)

    def test_bad_return(self):
        for p in PROBES:
            a, b, _, scan, _ = interval(p)
            pc, tapes, _ = seek(False, START, seed(1, 2, FIRST.w), a-ENTRY)
            row = next(expected(p)).split()
            n, fields = int(row[5]), list(map(int, row[8:]))
            self.assertEqual(transfer(pc, tapes, n, fields, div=False),
                             seek(False, pc, tapes, n)[1])
            for k in range(12):
                bad = fields.copy()
                bad[k] += 1
                with self.assertRaises(AssertionError):
                    transfer(pc, tapes, n, bad, div=False)
            with self.assertRaises(AssertionError):
                transfer(pc, tapes, n, fields)

    @skipUnless(os.environ.get("HASSE_DIV_EXE"), "native reader required")
    def test_native_serial(self):
        exe = Path(os.environ["HASSE_DIV_EXE"])
        w = 600000
        for phase, p in enumerate(PROBES):
            pc, entry, _ = seek(False, START, seed(1, 2, w), 2*w+3+18+phase*(w+1))
            with TemporaryDirectory() as tmp:
                log, prefix, rest = (Path(tmp)/name for name in ("log", "prefix", "rest"))
                args = pc, entry, phase, 17, 500018
                with patch("check_live_dispatch.seek", side_effect=AssertionError("serial seek")):
                    rows = NativeProbe(p, exe, 1, log).scan(*args, div=False)
                    prefix.write_bytes(b"".join(log.read_bytes().splitlines(keepends=True)[:29]))
                    run = NativeProbe(p, exe, 1, rest, prefix)
                    self.assertEqual(run.scan(*args, div=False), rows)
                self.assertEqual(prefix.read_bytes()+rest.read_bytes(), log.read_bytes())
                for left, right, scan, fields in rows:
                    self.assertEqual(scan, phase)
                    self.assertEqual(fields, tuple(state(seek(False, pc, entry, right-17)[1])))
                with patch("subprocess.check_output") as issue, self.assertRaises(AssertionError):
                    NativeProbe(p, exe, 2, rest).scan(*args, div=False)
                issue.assert_not_called()
