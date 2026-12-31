"""Check 256-bit truncated backward differences and rounding against direct evaluation."""
import os
from pathlib import Path
from unittest import TestCase, skipUnless
from unittest.mock import patch

from check_edge_low256 import LIMBS, MOD, TOP, above, at, backward, load, residues, total, words


class BoundTests(TestCase):
    def test_backward_at_zero(self):
        # nabla^k(t^4) at t=0. This uses values at negative arguments too.
        flat = list(backward((0, 0, 0, 0, 1), 0))
        self.assertEqual([sum(x << (64*i) for i, x in enumerate(flat[k:k+LIMBS]))
                          for k in range(0, len(flat), LIMBS)],
                         [0, MOD-1, 14, MOD-36, 24])
        self.assertEqual(words(-1), [2**64-1]*LIMBS)
        self.assertEqual(words(MOD+5), [5, 0, 0, 0])

    def test_exact_total(self):
        # Forward differences nonnegative with the first three positive.
        for p in ((1, 2, 1), (2, 3, 1), (1, 1, 1, 1, 1, 1, 1), (3, 2, 1, 1, 2**36, 9, 3)):
            for a, n in ((0, 1), (5, 37), (60, 100)):
                self.assertEqual(total(p, a, n), sum(at(p, a+i) for i in range(n)))
        # (t+1)^2 over a block: closed form against the differences.
        n = 2**20
        self.assertEqual(total((1, 2, 1), 0, n), n*(2*n*n+3*n+1)//6)

    def test_round_inwards(self):
        with patch("check_edge_low256.fractional_bounds", return_value=(5, 10)):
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
            table[LIMBS*d] ^= 1
        with self.assertRaises(AssertionError):
            residues(damage, (1, 1, 1), 0, 1)

    def test_damaged_sum(self):
        def damage(d, n, table, out):
            out[LIMBS] += 1
        with self.assertRaises(AssertionError):
            residues(damage, (1, 1, 1), 0, 5)


@skipUnless(os.environ.get("HASSE_LOW256_LIB"), "compile check_edge_low256.c")
class NativeTests(TestCase):
    def setUp(self):
        self.scan = load(Path(os.environ["HASSE_LOW256_LIB"]))

    def check_interval(self, p, a, b):
        values = [at(p, i) for i in range(a, b)]
        xs = [v % MOD for v in values]
        counts = residues(self.scan, p, a, b)
        # Compare each 64-bit word of every residue, masked to that word.
        self.assertEqual(counts, ([sum(((x >> (64*k)) & (2**64-1)).bit_count() for x in xs)
                                  for k in range(LIMBS)], sum(xs)))
        lo, hi = above(p, a, b, counts[1])
        high = sum((v >> 256).bit_count() for v in values)
        self.assertTrue(lo <= high <= hi)
        return counts

    def test_large_carries(self):
        for d in range(2, 7):
            for m in (2**64, 2**96, 2**128, 2**192, 2**256):
                p = (m-7, -3) + (0,)*(d-2) + (m+1,)
                self.check_interval(p, 2, 3)
                self.check_interval(p, 2, 1027)
        self.check_interval((MOD-2**60, 1, 1), 0, 5000)
        self.check_interval((MOD, MOD, MOD), 1, 8192)
        self.check_interval((2**70, 0, 0, 0, 0, 2**61), 0, 3000)

    def test_words_carry_together(self):
        # Differences that borrow across every word boundary.
        for k in range(1, LIMBS):
            base = 1 << (64*k)
            p = (base+12345, base//3+7, 2**61+1)
            self.check_interval(p, 0, 2000)

    def test_far_endpoint(self):
        for p in ((1, 2, 1), (17, -8, 5, 12, 2**36), (1, 0, 0, -1606078125,
                  247898272500000, -96383658412800000, 208971104256000000)):
            self.check_interval(p, 60555269-33333, 60555269)

    def test_bits_above_the_word(self):
        # Here the higher contribution is positive and must be bounded.
        for p in ((2**300, 0, 0, 1), (2**260+2**100, 3, 2**200, 5, 7)):
            self.check_interval(p, 1, 4001)


@skipUnless(os.environ.get("HASSE_LOW128_LIB") and os.environ.get("HASSE_LOW256_LIB"),
            "compile check_edge_low128.c and check_edge_low256.c")
class AgreementTests(TestCase):
    """The low half of the 256-bit count must reproduce the 128-bit library."""

    def setUp(self):
        from check_edge_low128 import load as load128
        self.wide = load(Path(os.environ["HASSE_LOW256_LIB"]))
        self.narrow = load128(Path(os.environ["HASSE_LOW128_LIB"]))

    def test_agree_on_low_half(self):
        from check_edge_low128 import residues as residues128
        for p in ((1, 2, 1), (2**130+5, -3, 2**70, 1), (17, -8, 5, 12, 2**36, -9, 3),
                  (2**200-7, 0, 0, 0, 0, 2**130+1)):
            for a, b in ((0, 1), (3, 3333), (2, 7001)):
                with self.subTest(p=p[-1], a=a, b=b):
                    low, residue = residues(self.wide, p, a, b)
                    x, y, r = residues128(self.narrow, p, a, b)
                    self.assertEqual((low[0], low[1]), (x, y))
                    self.assertEqual(residue % 2**128, r % 2**128)
                    values = [at(p, t) % MOD for t in range(a, b)]
                    self.assertEqual(residue, sum(values))
                    self.assertEqual(sum(low), sum(v.bit_count() for v in values))
                    self.assertLess(residue, (b-a) << 256)
