"""Synthetic return logs exercise the handoff, without observing new positions."""
from unittest import TestCase, main

from check_affine import W, seed
from check_live_dispatch import follow, native_rows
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
