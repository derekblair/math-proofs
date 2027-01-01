"""Small exhaustive checks of the polynomial residue argument."""
from itertools import product
import os
from pathlib import Path
from unittest import TestCase, skipUnless

from check_edge_balance import check_table, load, measure, progression, scan_job, tally
from check_edge_join import source
from check_interpolation import at


class BalanceTests(TestCase):
    def test_batch_checks(self):
        from ast import literal_eval
        code = source("Balance")
        rows = literal_eval(code.split("private def data : List (ℕ × ℕ) :=")[1].split("private def sample")[0].strip())
        self.assertEqual(check_table(code, rows), (780061, 844093))
        for bad in (code.replace("(2890,3038)", "(3038,2890)"), code.replace("16*0+i.val", "16*1+i.val"),
                    code.replace("exact group15 i", "exact group14 i"), code.replace("780061", "780062")):
            with self.assertRaises(AssertionError):
                check_table(bad, rows)

    def test_permutations(self):
        seen = set()
        for p in product((-3, 0, 1, 2), repeat=4):
            for a in range(-2, 6):
                for power in (2, 4, 6):
                    d, fixed, variable = progression(p, a, power)
                    seen.add(d)
                    modulus = 8 << d
                    length = 1 << power
                    for start in (0, length):
                        values = [at(p, a+8*i) for i in range(start, start+length)]
                        self.assertEqual({x % modulus for x in values}, {fixed})
                        width = 3+d+variable
                        mask = (1 << width)-1
                        words = [(x & mask)//modulus for x in values]
                        if variable:
                            self.assertEqual(sorted(words), list(range(length)))
                        else:
                            self.assertEqual(set(words), {0})
                        count = sum((x & mask).bit_count() for x in values)
                        ones, zeros = tally(d, fixed, variable)
                        self.assertEqual((count, length*width-count), (length*ones, length*zeros))
        self.assertEqual(seen, set(range(4)))

    def test_signed_sextic(self):
        p = (0, 0, 0, -1606078125, 247898272500000, -96383658412800000, 208971104256000000)
        power = 10
        for a in range(2, 10):
            d, fixed, variable = progression(p, a, power)
            ones, zeros = tally(d, fixed, variable)
            base = 3+d+variable
            mask = (1 << base)-1
            for offset in (0, 1, 6):
                values = [at(p, a+8*((offset << power)+i)) for i in range(1 << power)]
                self.assertEqual(sum((x & mask).bit_count() for x in values), ones << power)
                self.assertEqual(sum((~x & mask).bit_count() for x in values), zeros << power)

    def test_singular_class(self):
        # The derivative of t² at 4 vanishes mod 8. The first six bits
        # are constant but the next bit does not give a permutation.
        self.assertEqual(progression((0, 0, 1), 4), (3, 16, 0))
        self.assertEqual({(4+8*i)**2 % 128 for i in range(256)}, {16})
        with self.assertRaises(AssertionError):
            tally(1, 0, 3)


@skipUnless(os.environ.get("HASSE_BALANCE_LIB"), "compiled AVX2 counter required")
class NativeBalanceTests(TestCase):
    def test_blocks(self):
        scan = load(Path(os.environ["HASSE_BALANCE_LIB"]))
        masks = [0, 1, 2, 5, 63, 2**23-1, 2**25-1, 2**32-1]
        for p in ((-17,), (0, -3, 2), (2**90, -15, 0, 0, -2**39, 1, 19)):
            for a in (-50, 60555000):
                for n in (1, 43, 256):
                    actual = scan_job(scan, p, a, masks, n, 7)
                    for b, values in enumerate(actual):
                        for r, mask in enumerate(masks):
                            expected = sum((at(p, a+r+8*i) & mask).bit_count()
                                           for i in range(b*n, (b+1)*n))
                            self.assertEqual(values[r], expected)

    def test_final_difference(self):
        def broken(length, blocks, masks, table, sums):
            table[-1] ^= 1
        with self.assertRaises(AssertionError):
            scan_job(broken, (1,), 0, [1]*8, 3, 1)

    def test_moved_count(self):
        scan = load(Path(os.environ["HASSE_BALANCE_LIB"]))
        def change(*args):
            scan(*args)
            args[-1][0] += 1
            args[-1][8] -= 1
        with self.assertRaises(AssertionError):
            measure(change, ((0, 0, 1), 2, 60555268))


class SuffixTests(TestCase):
    def test_high_words(self):
        from unittest.mock import patch
        import check_edge_suffix as suffix

        # Fifteen short slices and nine remaining arguments at reduced width.
        with patch.object(suffix, "LENGTH", 4), patch.object(
                suffix, "progression", lambda p, a: progression(p, a, 2)):
            for p in ((0, 0, 1), (1, -1, 2), (0, 0, 2, 4)):
                job = (p, 2, 40)
                values = [at(p, x) for x in range(2, 41)]
                full = [x.bit_count() for x in values]
                parts = [sum(full[i:i+2]) for i in range(0, 30, 2)] + [sum(full[30:])]
                low = high = 0
                for i, value in enumerate(values[:32]):
                    d, _, variable = progression(p, 2+i%8, 2)
                    top, bottom = divmod(value, 8 << (d+variable))
                    low += bottom.bit_count()
                    high += top.bit_count()
                self.assertEqual(suffix.residual(job, parts, full[30:32], full[32:]),
                                 (low, high, sum(full[32:])))
                with self.assertRaises(AssertionError):
                    suffix.residual(job, parts, full[30:31], full[32:])

    @skipUnless(os.environ.get("HASSE_LOW256_LIB"), "compiled 256-bit counter required")
    def test_two_sides(self):
        from unittest.mock import patch
        from check_edge_low256 import load as load256
        import check_edge_suffix as suffix

        scan = load256(os.environ["HASSE_LOW256_LIB"])
        p = (1, -3, 2)
        with patch.object(suffix, "LENGTH", 4), patch.object(suffix, "bounds", return_value=(32, 41)):
            pair = suffix.split(scan, (p, 2, 40))
            for part, a, b in zip(pair, (32, 34), (34, 41), strict=True):
                xs = [at(p, x) for x in range(a, b)]
                self.assertEqual(part, ([sum(x.bit_count() for x in xs), 0, 0, 0], sum(xs)))
            for first in (0, 9):
                with self.assertRaises(AssertionError):
                    suffix.split(scan, (p, first, 40))

    def test_value_sum(self):
        from unittest.mock import patch
        import check_edge_suffix as suffix

        job = ((0, 0, 1), 2, 60555268)
        with patch.object(suffix, "residues", return_value=([0]*4, 0)), self.assertRaises(AssertionError):
            suffix.split(None, job)


@skipUnless(os.environ.get("HASSE_BALANCE_LIB"), "compiled forward counter required")
class DirectTests(TestCase):
    def test_shifted_words(self):
        from check_edge_suffix import direct, load_remaining
        scan = load_remaining(Path(os.environ["HASSE_BALANCE_LIB"]))
        drops = (0, 63, 6, 23, 24, 25, 31, 1)
        for p in ((2**256-1,), (1, -3, 2), (1, -3, 2, 0, 2**90, 0, 2**180)):
            for cut, n in ((0, 35), (8, 8), (128, 131)):
                result = direct(scan, (p, 2, n+1), cut, drops)
                expected = [0]*9
                for i in range(n):
                    r = i%8 if i < cut else 8
                    value = at(p, i+2)
                    expected[r] += (value >> (drops[r] if r < 8 else 0)).bit_count()
                self.assertEqual(tuple(expected), result)

    def test_guards(self):
        from check_edge_suffix import direct
        for p, cut, shifts in (((1,), 4, [6]*8), ((2**256,), 8, [6]*8),
                               ((1,), 8, [64]*8), ((1,), 16, [6]*8), ((1,), 8, [6]*7)):
            with self.assertRaises(AssertionError):
                direct(None, (p, 2, 9), cut, shifts)

    def test_difference_corruption(self):
        from check_edge_suffix import direct
        def broken(degree, cut, n, shifts, table, totals):
            table[0] ^= 1
        with self.assertRaises(AssertionError):
            direct(broken, ((1,), 2, 9), 8, [6]*8)
