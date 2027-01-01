"""Compare residue sums with literal evaluation, including orbit wraps."""
import os
from pathlib import Path
from unittest import TestCase, main, skipUnless
from unittest.mock import patch

from check_edge_residues import load, low_parts, screen


@skipUnless(os.environ.get("HASSE_RESIDUE_LIB"), "compiled residue library")
class ResidueTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = load(Path(os.environ["HASSE_RESIDUE_LIB"]))

    def test_every_stride(self):
        for v in range(4096):
            b = (v*1237 + 101) % 4096
            period = 4096 // (v & -v) if v else 1
            n = period + 3
            self.assertEqual(self.lib.upper_count(b, v, n),
                             sum(((b+i*v) % 4096).bit_count() for i in range(n)))

    def test_zero_and_wrap(self):
        # A zero has no set bits, so prefixes without the extra unit can tie.
        for v in (0, 1, 5, 2048, 4095):
            for b in (0, v, (-v) % 4096):
                for n in (0, 1, 2, 4095, 4096, 8193):
                    self.assertEqual(self.lib.upper_count(b, v, n),
                                     sum(((b+i*v) % 4096).bit_count() for i in range(n)))
        self.assertEqual(self.lib.upper_count(4095, 0, 2**32-1), 12*(2**32-1))

    def test_polynomial_cuts(self):
        for p in [(0,), (-1,), (0, 1), (2**80, -5, 2**48+31),
                  (0, -1, 3, 2**105, -211, 3, -2**103-7)]:
            for cuts in [[0, 0, 0], [3, 4, 4095, 4096, 4096, 8193, 28191],
                         [2**32-4099, 2**32-4098, 2**32-1]]:
                parts = low_parts(self.lib, p, cuts)
                for a, b, counts in zip(cuts[:-1], cuts[1:], parts, strict=True):
                    xs = [sum(c*t**i for i, c in enumerate(p)) for t in range(a, b)]
                    self.assertEqual(counts, tuple(sum(((x >> j) & mask).bit_count()
                                                       for x in xs)
                                                   for j, mask in [(0, 255), (0, 4095), (12, 4095)]))

    def test_amount_bounds(self):
        cuts = [2, 3, 100, 100, 4097, 50000]
        p = (-8, 6, 7, 11)
        parts, limits = screen(self.lib, p, cuts)
        for a, b, (_, low, high), (exact, lo, hi) in zip(
                cuts[:-1], cuts[1:], parts, limits, strict=True):
            xs = [-8+6*t+7*t*t+11*t**3 for t in range(a, b)]
            self.assertEqual(exact, low+high)
            self.assertEqual(exact, sum((x % 2**24).bit_count() for x in xs))
            self.assertLessEqual(lo, sum(x.bit_count() for x in xs))
            self.assertGreaterEqual(hi, sum(x.bit_count() for x in xs))

    def test_invalid_inputs(self):
        for p, cuts in [((), [0, 1]), ((1,)*8, [0, 1]), ((1,), []), ((1,), [-1, 0]),
                        ((1,), [0, 2, 1]), ((1,), [1, 2**32])]:
            with self.assertRaises(AssertionError):
                low_parts(self.lib, p, cuts)
        with self.assertRaises(AssertionError):
            screen(self.lib, (5, -3, 1), [2, 5])

    def test_bad_byte_or_high_half(self):
        for bad in [(0, 1, 0), (1, 1, 1)]:
            with patch("check_edge_residues.low_parts", return_value=[bad]):
                with self.assertRaises(AssertionError):
                    screen(self.lib, (1,), [0, 1])


if __name__ == "__main__":
    main()
