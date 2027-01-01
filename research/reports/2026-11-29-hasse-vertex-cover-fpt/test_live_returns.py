"""Synthetic logs and short native segments exercise the live handoff."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch
from unittest import TestCase, main, skipUnless

from check_affine import START, W, seed
from check_affine_focus import seek
from check_div_gaps import state
from check_live_dispatch import NativeProbe, follow, native_rows
from check_probe_lean import predictions
from check_probe_slices import address


class Returns(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines = [r.replace("ProbeReturn", "Division") for r in predictions()
                     if int(r.split()[1]) in (37, 38, 39)]

    def simulate(self, lines):
        records = []
        result = follow(9, address(36)[2], seed(1, 1, W), records, native_rows(lines))
        return result, records

    def test_handoff(self):
        records = []
        result = follow(9, address(36)[2], seed(1, 1, W), records)
        for lines in (self.lines, self.lines[56:112], self.lines[:56]+self.lines[112:]):
            self.assertEqual(self.simulate(lines), (result, records))

    def test_first_probe(self):
        rows = [r.replace("ProbeReturn 36 ", "Division 9 ") for r in predictions()
                if r.startswith("ProbeReturn 36 ")]
        native = native_rows(rows, initial=True)
        self.assertEqual(list(native), [36])
        native.update(native_rows(self.lines))
        records = []
        result = follow(9, address(36)[2], seed(1, 1, W), records, native)
        self.assertEqual((result, records), self.simulate(self.lines))
        for invalid in (rows[:-1], rows*2, self.lines):
            with self.assertRaises(AssertionError):
                native_rows(invalid, initial=True)

    @skipUnless(os.environ.get("HASSE_DIV_EXE"), "compiled division checker required")
    def test_live_native(self):
        # All four stable phases, including partial pages in the native slices.
        width = 600000
        for phase in range(4):
            pc, entry, spare = seek(True, START, seed(1, 1, width), 4*width+5+18+phase*(width+1))
            self.assertFalse(spare)
            with TemporaryDirectory() as tmp:
                log = Path(tmp) / "return.log"
                run = NativeProbe(41, Path(os.environ["HASSE_DIV_EXE"]), 2, log)
                rows = run.scan(pc, entry, phase, 17, 500018)
                self.assertEqual(len(rows), 56)
                lines = log.read_text().splitlines()
                self.assertEqual(native_rows(lines)[41], [(a,b,i,list(s)) for a,b,i,s in rows])
                for a, b, i, fields in rows:
                    label, tapes, spare = seek(True, pc, entry, b-17)
                    self.assertEqual((i, label, spare, fields), (phase, pc, 0, tuple(state(tapes))))
                with self.assertRaises(FileExistsError):
                    run.scan(pc, entry, phase, 17, 500018)

    def test_launch_uses_entry(self):
        # Issue the entire computed scan with a synthetic worker response.
        p = 39
        lines = self.lines[-56:]
        expected = {int(line.split()[2]): line.split()[5:] for line in lines}
        def respond(args, *, input, text):
            data = list(map(int, input.split()))
            n, phase = data[:2]
            for row in expected.values():
                if list(map(int, row[:3])) != [n, phase, 793]:
                    continue
                fields = list(map(int, row[3:]))
                before = fields.copy()
                for k in data[2:4]:
                    before[2*k] += n
                    before[2*k+1] += n
                for k in data[4:6]:
                    before[2*k] -= n
                    before[2*k+1] -= n
                if before == data[7:-2]:
                    return " ".join(row)
            self.fail("bad entry to live worker")
        with TemporaryDirectory() as tmp, patch("subprocess.check_output", side_effect=respond):
            log = Path(tmp) / "live"
            run = NativeProbe(p, Path(tmp) / "fixture", 3, log)
            records = []
            result = follow(9, address(36)[2], seed(1,1,W), records, launch=run)
            self.assertEqual(log.read_text().splitlines(), lines)
            self.assertEqual((result, records), self.simulate(lines))

    @skipUnless(os.environ.get("HASSE_DIV_EXE"), "compiled division checker required")
    def test_serial_restart(self):
        exe = Path(os.environ["HASSE_DIV_EXE"])
        w = 600000
        for phase in range(4):
            pc, entry, _ = seek(True, START, seed(1, 1, w), 4*w+5+18+phase*(w+1))
            with TemporaryDirectory() as tmp:
                log, saved, rest = (Path(tmp)/name for name in ("log", "prefix", "rest"))
                args = pc, entry, phase, 17, 500018
                parallel = NativeProbe(49, exe, 2, log).scan(*args)
                lines = log.read_bytes().splitlines(keepends=True)
                with patch("check_live_dispatch.seek", side_effect=AssertionError("serial seek")):
                    for cut in (0, 1, 27, 55, 56):
                        path = Path(tmp)/str(cut)
                        saved.write_bytes(b"".join(lines[:cut]))
                        serial = NativeProbe(49, exe, 1, path, saved if cut else None)
                        self.assertEqual(serial.scan(*args), parallel)
                        self.assertEqual(saved.read_bytes()+path.read_bytes(), log.read_bytes())
                    for bad in (b"", lines[1], lines[0][:-1], lines[0]*2, log.read_bytes()+lines[0],
                                lines[0].replace(b" 49 ", b" 47 "), lines[0].replace(b" 793 ", b" 794 ")):
                        saved.write_bytes(bad)
                        with patch("subprocess.check_output") as run, self.assertRaises(AssertionError):
                            NativeProbe(49, exe, 1, rest, saved).scan(*args)
                        run.assert_not_called()
                        self.assertFalse(rest.exists())

    @skipUnless(os.environ.get("HASSE_DIV_EXE"), "compiled division checker required")
    def test_parallel_page_pairs(self):
        from check_column_index import Columns
        from check_div_gaps import request
        block = 65536*8192
        for n in (2*block, 3*block+8192+259):
            c = Columns(True, n+30, 1, 1)
            a = 2+c.w+1
            for tape, fault in ((-1, -1), (0, 2*block-1), (0, n-1), (1, 2*block-1), (1, n-1)):
                data, want = request(c, 1, 1, a, a+n, tape, fault)
                proc = subprocess.run([os.environ["HASSE_DIV_EXE"]], text=True, input=data,
                                      capture_output=True)
                if fault < 0:
                    self.assertEqual(proc.returncode, 0)
                    self.assertEqual(tuple(map(int, proc.stdout.split())), want)
                else:
                    self.assertEqual(proc.returncode, 1, proc.stderr)
                    self.assertIn("Assertion", proc.stderr)
                    self.assertFalse(proc.stdout)

    def test_bad_native_return(self):
        with TemporaryDirectory() as tmp, patch("subprocess.check_output", return_value="1 0 793"):
            log = Path(tmp) / "rejected"
            run = NativeProbe(39, Path(tmp) / "fixture", 1, log)
            with self.assertRaises(AssertionError):
                follow(9, address(36)[2], seed(1,1,W), [], launch=run)
            self.assertEqual(log.read_bytes(), b"")

    def test_integrity(self):
        for bad in ([], self.lines[1:], self.lines[:-1], self.lines[:55]+self.lines[56:],
                    self.lines*2, self.lines[56:]+self.lines[:56]):
            with self.assertRaises(AssertionError):
                native_rows(bad)
        for index in range(1, 20):
            lines = self.lines.copy()
            data = lines[87].split()
            data[index] = str(int(data[index])+1)
            lines[87] = " ".join(data)
            with self.assertRaises(AssertionError):
                self.simulate(lines)


if __name__ == "__main__":
    main()
