"""Compare tiled GMP updates to arbitrary-precision and scalar calculations."""
import os
from pathlib import Path
from random import Random
from unittest import TestCase, skipUnless
from unittest.mock import patch

from check_edge_sweep import load, sweep_words, table
from check_interpolation import at


@skipUnless(os.environ.get("HASSE_SWEEP_LIB"), "GMP sweep library required")
class SweepTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sweep = load(Path(os.environ["HASSE_SWEEP_LIB"]))

    def test_word_order(self):
        with patch("check_edge_sweep.sys.byteorder", "big"), self.assertRaises(RuntimeError):
            sweep_words(self.sweep, [1], 1, 1, 1)

    def test_tiled_carries(self):
        rng = Random(187)
        for limbs in (1, 17, 255, 256, 257, 512, 513, 777):
            for degree in range(7):
                row = [rng.getrandbits(64*limbs-42) for _ in range(degree+1)]
                counts, final = sweep_words(self.sweep, row, limbs, 4, 13)
                expected = []
                for _ in range(4):
                    total = 0
                    for _ in range(13):
                        total += row[0].bit_count()
                        row = [x+y for x, y in zip(row, row[1:])]+row[-1:]
                    expected.append(total)
                self.assertEqual(counts, expected)
                self.assertEqual(final, row)

    def test_carry_crosses_two_tiles(self):
        # A carry into an all-ones middle tile propagates again on add_1.
        row = [(1 << 32768)-1, 1]
        counts, final = sweep_words(self.sweep, row, 513, 2, 1)
        self.assertEqual(counts, [32768, 1])
        self.assertEqual(final, [(1 << 32768)+1, 1])

    def test_unaligned_fields(self):
        for p in ((3,), (2, 7, 3), (1, -7, 6, 4), (9, -3, 1, 4, 0, -1, 1)):
            block = 431
            start = 19
            size = 3*5*block
            end = start+size
            width = at(p, end+len(p)*block).bit_length()
            row = table(p, start, width, block)
            counts, final = sweep_words(self.sweep, row, (width*block+63)//64, 3, 5)
            self.assertEqual(final, table(p, end, width, block))
            self.assertEqual(counts, [sum(at(p, t+i).bit_count() for i in range(5*block))
                                      for t in range(start, end, 5*block)])

    def test_exact_shape(self):
        row = [0, 0, 0, 0, 0, 0, 1]
        counts, final = sweep_words(self.sweep, row, 2, 15, 231)
        from math import comb
        self.assertEqual(counts, [sum(comb(i, 6).bit_count() for i in range(k, k+231))
                                  for k in range(0, 15*231, 231)])
        self.assertEqual(final, [comb(15*231, 6-j) for j in range(7)])
        for bad in (-1, 2**128):
            with self.assertRaises(OverflowError):
                sweep_words(self.sweep, [bad], 2, 1, 1)
