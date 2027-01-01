"""Check byte and high-bit bounds and the one-edge doubling thresholds."""
from contextlib import redirect_stdout
from io import StringIO
import json
from unittest import TestCase, main

from check_edge_bounds import HERE, check_amounts, check_clocks, extrema, ranges
from check_edge_thresholds import threshold
from check_edge_windows import candidates, window


class WindowTests(TestCase):
    def test_all_small_residues(self):
        for lo in range(10):
            for hi in range(lo, 24):
                for d in range(1, 20):
                    for r in range(d):
                        matches = [j for j in range(lo, hi+1) if j % d == r]
                        self.assertEqual(candidates(lo, hi, r, d),
                                         (matches[0], matches[-1]) if matches else None)

    def test_least_modulus(self):
        for a in (0, 1, 5, 2**3472-11):
            for b in range(a, a+20):
                for t in range(a, b+1):
                    d, k = window(a, b, t)
                    for m in range(1, b-a+3):
                        self.assertEqual(candidates(a, b, t % m, m) == (t, t), m >= d)
                    self.assertLessEqual(d, 2**k)
                    self.assertTrue(k == 0 or 2**(k-1) < d)

    def test_distance_requires_strict_inequality(self):
        center = 189863551316776
        a, b = 152584961755931, 230547687755321
        d, k = window(a, b, center)
        self.assertEqual((d, k), (40684136438546, 46))
        self.assertLess(d, b-a)
        self.assertEqual(candidates(a, b, center % (1 << 45), 1 << 45),
                         (center-2**45, center+2**45))
        for t in (a-1, b+1):
            with self.assertRaises(AssertionError):
                window(a, b, t)


class ThresholdTests(TestCase):
    def test_closed_upper_endpoint(self):
        for k in (2, 3, 2472, 3468, 3470, 3472):
            self.assertEqual(threshold(2**(k-1)+1, 2**k), k)
            self.assertEqual(threshold(2**k, 2**k), k)

    def test_crossing_power(self):
        for k in (2, 3, 2472, 3468, 3470, 3472):
            with self.assertRaises(AssertionError):
                threshold(2**(k-1), 2**k)
            with self.assertRaises(AssertionError):
                threshold(2**k, 2**k+11)
        for a, b in ((1, 2), (3, 2)):
            with self.assertRaises(AssertionError):
                threshold(a, b)

    def test_literal_doubling(self):
        def attempts(t):
            fuel = 1
            k = 0
            while fuel < t:
                fuel *= 2
                k += 1
            return k
        for lo in range(2, 130):
            for hi in range(lo, 130):
                if attempts(lo) == attempts(hi):
                    self.assertEqual(threshold(lo, hi), attempts(lo))
                else:
                    with self.assertRaises(AssertionError):
                        threshold(lo, hi)


class BoundsTests(TestCase):
    def test_all_intervals(self):
        for a in range(256):
            lo, hi = 8, 0
            for b in range(a, 256):
                lo, hi = min(lo, b.bit_count()), max(hi, b.bit_count())
                self.assertEqual(extrema(a, b), (lo, hi))

    def test_bytes_and_prefix(self):
        cuts = [3, 4, 254, 255, 256, 256, 257, 512, 1234, 7000]
        for p in [(1,), (0, 256), (-3, -2, 1, 2), (5, 0, 17, 0, -8, 111, 2**105)]:
            actual = list(ranges(p, cuts))
            self.assertEqual(len(actual), len(cuts)-1)
            for a, b, (low, minimum, maximum) in zip(cuts[:-1], cuts[1:], actual, strict=True):
                values = [sum(c*t**j for j, c in enumerate(p)) for t in range(a, b)]
                self.assertEqual(low, sum((x % 256).bit_count() for x in values))
                self.assertLessEqual(minimum, sum(x.bit_count() for x in values))
                self.assertGreaterEqual(maximum, sum(x.bit_count() for x in values))

    def test_invalid_horner_and_partition(self):
        for p, cuts in [((10, -4, 1), [2, 4]), ((2, 1), [3, 2]), ((0, 1), [0, 1])]:
            with self.assertRaises(AssertionError):
                list(ranges(p, cuts))

    def test_shared_clock_error(self):
        saved = json.loads((HERE / "clock-predictions.json").read_text())["one_edge"]
        bases = {row["n"]: {k: int(row[k])-189863551316776 for k in ("grid", "paired", "adaptive")}
                 for row in saved}
        endpoints = 155590607294783, 224422060904290
        with redirect_stdout(StringIO()):
            check_clocks(saved, bases, *endpoints)
            with self.assertRaises(AssertionError):
                check_clocks(saved, bases, *endpoints, unfixed=(14, 14, 15, 16))
            exact = 189863551316776
            check_clocks(saved, bases, exact, exact, unfixed=(0, 0, 0, 0))
            for name in ("paired", "adaptive"):
                saved[1][name] = str(int(saved[1][name])+10**16)
            with self.assertRaises(AssertionError):
                check_clocks(saved, bases, *endpoints)

    def test_corrupted_amounts(self):
        limits = {"a": [(1, 4, 7), (2, 8, 10)]}
        check_amounts(limits, {"a": [4, 10]})
        for values in [[], [5], [3, 10], [7, 11], [10, 4], [6, 8, 0]]:
            with self.assertRaises((ValueError, AssertionError)):
                check_amounts(limits, {"a": values})
        with self.assertRaises(AssertionError):
            check_amounts(limits, {})


if __name__ == "__main__":
    main()
