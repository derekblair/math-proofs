"""Independent short counts, exact fraction checks and native orbit tests."""
from fractions import Fraction
from math import gcd
import os
from pathlib import Path
from unittest import TestCase, main, skipUnless

from check_edge_curvature import (B, BASE, RUN, at, deficit, fractional_bounds,
                                  high_bounds, initial, low_parts, mean_bound)


class CurvatureTests(TestCase):
    def test_tied_phases(self):
        for k in range(2, 11):
            for b in range(1, 19):
                for a in range(b):
                    score = min(sum((x+i*a) % b for i in range(k)) for x in range(b))
                    self.assertEqual(deficit(k, a, b), Fraction(1, 2)-Fraction(score, k*b))

    def test_farey_trapezoids(self):
        for k in range(2, 20):
            points = sorted(Fraction(a, b) for b in range(1, k)
                            for a in range(b+1) if gcd(a, b) == 1)
            total = 0
            for x, y in zip(points, points[1:]):
                d = (deficit(k, x.numerator, x.denominator) +
                     deficit(k, y.numerator, y.denominator))/2
                middle = (x+y)/2
                self.assertLessEqual(deficit(k, middle.numerator, middle.denominator), d)
                total += d*(y-x)
            self.assertEqual(mean_bound(k), total)

    def test_fractional_bounds(self):
        for p in ((1, 0, 1), (13, -7, 5, 8), (1, -4, 9, 0, 1, -3, 13),
                  (2**160, 0, 2**90), (2**32-3, 1, 1)):
            for a, b in ((0, 1), (1, 3), (0, 23), (6, 127), (124, 4133)):
                xs = [at(p, t) for t in range(a, b)]
                for w in (0, 2, 15, 30, 100, 170):
                    actual = sum((x >> w).bit_count() for x in xs)
                    target = actual+Fraction(sum(x % (1 << w) for x in xs), 1 << w)
                    low, high = fractional_bounds(p, a, b, w)
                    self.assertLessEqual(low, target)
                    self.assertGreaterEqual(high, target)
                    low, high = high_bounds((p, a, b-1), w)
                    self.assertLessEqual(low, actual)
                    self.assertGreaterEqual(high, actual)

    def test_long_convex_window(self):
        p = (-1941, 9, 3, 7, 4)
        a, b = 7, 100003
        actual = sum((at(p, i) >> 12).bit_count() for i in range(a, b))
        low, high = high_bounds((p, a, b-1), 12)
        self.assertTrue(0 < low <= actual <= high < (at(p, b).bit_length()-12)*(b-a))

    def test_fail_closed(self):
        for p in ((1,), (3, 4), (0, 1, 1), (1, -3, 2), (15, 15, -2), (3, 5, 12, -1)):
            with self.assertRaises(AssertionError):
                initial(p, 0)
        for args in ((1, 1, 0), (2, 1, 0), (1, 2, -1)):
            with self.assertRaises(AssertionError):
                fractional_bounds((1, 2, 3), *args)

    @skipUnless(os.environ.get("HASSE_ORBIT_LIB"), "compiled orbit library")
    def test_native_orbits(self):
        # Test the two stride ranges, reversal and the half-period case.
        jobs = {}
        for v in (0, 1, B//4, B//2-1, B//2, B//2+1, B-1, -3):
            p = (-12121, v)
            low = RUN*sum((at(p, r) % B).bit_count() for r in range(B))
            g = gcd(v, B)
            # Count complete periods and use an independent prefix for the rest.
            prefix = []
            high = 0
            for z in range(g):
                period = B//g
                values = [((z+i*v) % B).bit_count() for i in range(period)]
                sums = [0]
                for x in values+values:
                    sums.append(sums[-1]+x)
                full, rem = divmod(RUN, period)
                prefix.append({(z+i*v) % B: full*sums[period]+sums[i+rem]-sums[i]
                               for i in range(period)})
            for r in range(B):
                y = at(p, r)//B % B
                high += prefix[y % g][y]
            jobs[p, 0, BASE-1] = (low, high)
        p = (2**80-3, 0, B, -2*B, 3*B, 0, B)
        # This polynomial repeats modulo B^2 with period B.
        jobs[p, 7, BASE+4] = tuple(
            RUN*sum(((at(p, r) >> shift) % B).bit_count() for r in range(B)) -
            sum(((at(p, r) >> shift) % B).bit_count() for r in (5, 6))
            for shift in (0, 15))
        self.assertEqual(dict(low_parts(Path(os.environ["HASSE_ORBIT_LIB"]), jobs)), jobs)


if __name__ == "__main__":
    main()
