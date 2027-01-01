"""Check truncated backward differences and rounding against direct integer evaluation."""
import os
from pathlib import Path
from unittest import TestCase, skipUnless
from unittest.mock import patch

from check_edge_low128 import MOD, above, at, backward, load, residues


class BoundTests(TestCase):
    def test_backward_at_zero(self):
        # nabla^k(t^4) at t=0. This uses values at negative arguments too.
        words = list(backward((0, 0, 0, 0, 1), 0))
        self.assertEqual([x+(y << 64) for x, y in zip(words[::2], words[1::2])],
                         [0, MOD-1, 14, MOD-36, 24])

    def test_round_inwards(self):
        with patch("check_edge_low128.fractional_bounds", return_value=(5, 10)):
            for r, pair in ((0, (5, 10)), (1, (5, 9)), (MOD-1, (5, 9)),
                            (MOD, (4, 9)), (MOD+1, (4, 8))):
                self.assertEqual(above((MOD, 1, 1), 0, 10, r), pair)

    def test_reject_bad_inputs(self):
        for p, a, b in [((0, 1), 1, 2), ((1,)*8, 1, 2), ((1, 1, 1), 0, 0),
                        ((1, 1, 1), 1, 1+2**32)]:
            with self.assertRaises(AssertionError):
                residues(None, p, a, b)

    def test_damaged_return(self):
        def damage(d, n, table, out):
            table[2*d] ^= 1
        with self.assertRaises(AssertionError):
            residues(damage, (1, 1, 1), 0, 1)


@skipUnless(os.environ.get("HASSE_LOW128_LIB"), "compile check_edge_low128.c")
class NativeTests(TestCase):
    def setUp(self):
        self.scan = load(Path(os.environ["HASSE_LOW128_LIB"]))

    def check_interval(self, p, a, b):
        values = [at(p, i) for i in range(a, b)]
        xs = [v % MOD for v in values]
        counts = residues(self.scan, p, a, b)
        self.assertEqual(counts, (sum((x % 2**64).bit_count() for x in xs),
                                  sum((x >> 64).bit_count() for x in xs), sum(xs)))
        lo, hi = above(p, a, b, counts[2])
        self.assertTrue(lo <= sum((v >> 128).bit_count() for v in values) <= hi)

    def test_large_carries(self):
        for d in range(2, 7):
            for m in (2**64, 2**96, MOD, 2**192):
                p = (m-7, -3) + (0,)*(d-2) + (m+1,)
                self.check_interval(p, 2, 3)
                self.check_interval(p, 2, 1027)
        self.check_interval((MOD-2**60, 1, 1), 0, 5000)
        self.check_interval((MOD, MOD, MOD), 1, 8192)

    def test_far_endpoint(self):
        for p in ((1, 2, 1), (17, -8, 5, 12, 2**36), (1, 0, 0, -1606078125,
                  247898272500000, -96383658412800000, 208971104256000000)):
            self.check_interval(p, 60555269-33333, 60555269)
