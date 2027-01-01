"""Check byte and high-bit bounds and the one-edge doubling thresholds."""
from contextlib import redirect_stdout
from io import StringIO
import json
from unittest import TestCase, main

from check_edge_allocations import (EARLY, HIGH, LOW, POINTS, STEADY, TARGET, VISITS,
                                    WIDTH, agrees, allocations, alternative, classify,
                                    lifts, validate)
from check_edge_bounds import HERE, check_amounts, check_clocks, extrema, ranges
from check_edge_thresholds import threshold
from check_edge_windows import GRID_BITS, candidates, grid_decode, window


class AllocationTests(TestCase):
    def test_weak_compositions(self):
        from itertools import product
        for n in range(9):
            expected = [w for w in product(range(n+1), repeat=4) if sum(w) == n]
            self.assertEqual(list(allocations(n)), expected)

    def test_classification(self):
        witnesses = []
        self.assertEqual(classify(3, witnesses), (20, []))
        for witness in witnesses:
            validate(*witness)
            self.assertNotEqual(witness[0], TARGET)
        for widths in allocations(3):
            self.assertTrue(any(agrees(w[0], widths) for w in witnesses))

    def test_unfiltered_search(self):
        for widths in (GRID_BITS, (22, 22, 22, 66), (49, 22, 22, 39), (23, 23, 27, 60)):
            full = alternative(widths, exhaustive=True)
            self.assertEqual(alternative(widths), full)
            if full:
                validate(*full)
                self.assertTrue(agrees(full[0], widths))

    def test_signed_lifts(self):
        for lo in range(-8, 9):
            for hi in range(lo-1, 10):
                for k in range(5):
                    for r in range(-8, 9):
                        expected = [x for x in range(lo, hi+1) if (x-r) % (1 << k) == 0]
                        self.assertEqual(list(lifts(lo, hi, r, k)), expected)

    def test_model_endpoints(self):
        for e, s in ((0, 0), (EARLY, VISITS)):
            for price, shift in ((LOW, -1), (HIGH, 1)):
                values = [(666108475+11*i)*(e+(POINTS+i-20)*s)+(POINTS+i)*price
                          for i in range(4)]
                validate(values, e, s)
                for i in range(4):
                    bad = [x + (shift if j >= i else 0) for j, x in enumerate(values)]
                    with self.assertRaises(AssertionError):
                        validate(bad, e, s)
        for e, s in ((-1, 7926), (EARLY+1, 7926), (0, -1), (0, VISITS+1)):
            with self.assertRaises(AssertionError):
                validate(TARGET, e, s)

    def test_one_bit_less(self):
        # Both directions of the lift, including a pivot at the far end.
        for widths in (GRID_BITS, GRID_BITS[::-1]):
            self.assertIsNone(alternative(widths))
            for i in range(4):
                smaller = list(widths)
                smaller[i] -= 1
                values, early, steady = alternative(smaller)
                validate(values, early, steady)
                self.assertNotEqual(values, TARGET)
                self.assertTrue(agrees(values, smaller))
                self.assertFalse(agrees(values, widths))


class WindowTests(TestCase):
    def test_determinant_orders(self):
        from collections import Counter
        from check_edge_inspections import order_bound, visits

        counts, limit = order_bound()
        actual = Counter(sum(c is not None for c in cols) for _, cols, _ in visits(1))
        self.assertEqual([actual[d] for d in range(7)], counts)
        self.assertEqual((sum(counts[:5]), sum(counts[5:])), (22_791, 3_234))
        self.assertEqual(limit, 457_271_896_512_159)

    def test_single_clock_window(self):
        from check_edge_inspections import order_bound

        low, high = 60_555_267*26_025, order_bound()[1]
        tail = 189_863_551_316_776
        rows = json.loads((HERE/"clock-predictions.json").read_text())["one_edge"]
        for row in rows:
            for machine in ("paired", "adaptive"):
                target = int(row[machine])
                delta = target-tail

                def matches(width):
                    return list(lifts(low+delta, high+delta, target % (1 << width), width))

                self.assertEqual(matches(48), [target])
                # Both aliases lie in the interval. Neither is an observed clock.
                self.assertEqual(matches(47), [target-(1 << 47), target, target+(1 << 47)])

    def test_literal_readings(self):
        from itertools import product
        from check_edge_advance import read_prices
        from check_edge_thresholds import bracket, grid

        prices = read_prices()
        rows = json.loads((HERE/"clock-predictions.json").read_text())["one_edge"]
        proof = (HERE/"HasseEdgeReadings.lean").read_text()
        inputs = []
        for m, (bits, row) in enumerate(zip(GRID_BITS, rows, strict=True)):
            n = m+3
            fixed, _, grid_fixed, outside = bracket(n, prices)
            _, _, width, points = grid(2, n)
            upper = fixed + points*(width+3)*VISITS + 11
            cost = int(row["grid"])-grid_fixed
            p = int(row["paired"])
            self.assertEqual((n, fixed+cost, p+11), (row["n"], p, int(row["adaptive"])))
            self.assertLessEqual(p+11, upper)
            self.assertEqual(fixed//10**22, upper//10**22)
            self.assertNotEqual(fixed//10**21, upper//10**21)
            low = p % (1 << bits)
            self.assertLess(low+11, 1 << bits)
            target = f'edgeTime {m} {outside} {row["grid"]} (replayBase {m})'
            self.assertIn(f"Row {m} ({target}) {bits} {low} {cost % (1 << bits)}", proof)
            self.assertIn(f"reading {m} (b {m}) % 2^{bits} = {low} + (if b {m} then 11 else 0)", proof)
            inputs.append((fixed, p, bits))
        for shifts in product((0, 11), repeat=4):
            residues = [((p+k) % (1 << w) - fixed - k) % (1 << w)
                        for (fixed, p, w), k in zip(inputs, shifts, strict=True)]
            self.assertEqual(grid_decode(residues)[0], list(TARGET))

    def test_joint_grid_residues(self):
        self.assertEqual(GRID_BITS, (49, 22, 22, 40))
        observed = [282483455509612, 3258275, 2130672, 800094047280]
        totals = [319706316430859650156, 319706326990010300323,
                  319706337549161104112, 319706348108312103984]
        self.assertEqual(grid_decode(observed), (totals, (28, 7926), (0, 442263)))
        # The interval inference must be sensitive to the data, even
        # when a one-tick change remains compatible with the bounds.
        for i in range(4):
            shifted = observed.copy()
            shifted[i] += 1
            expected = totals.copy()
            expected[i] += 1
            self.assertEqual(grid_decode(shifted)[0], expected)

    def test_missing_and_ambiguous_grid_data(self):
        observed = [282483455509612, 3258275, 2130672, 800094047280]
        for invalid in (observed[:-1], observed+[0], [-1]+observed[1:]):
            with self.assertRaises(AssertionError):
                grid_decode(invalid)
        for i, bits in enumerate(GRID_BITS):
            for value in (1 << bits, observed[i] ^ (1 << (bits-1))):
                invalid = observed.copy()
                invalid[i] = value
                with self.assertRaises(AssertionError):
                    grid_decode(invalid)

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


class SplitReadingTests(TestCase):
    """Alternative tuples witness ambiguity of the bounds only."""
    widths = (49, 22, 22, 24)
    positions = (*range(50, 58), 59, 63, 66, 68)
    upper = sum(1 << b for b in positions)

    @classmethod
    def setUpClass(cls):
        rows = json.loads((HERE/"clock-predictions.json").read_text())["one_edge"]
        cls.paired = tuple(int(row["paired"]) for row in rows)
        cls.adaptive = tuple(int(row["adaptive"]) for row in rows)

    def test_controller_choices(self):
        from itertools import product
        self.assertEqual(sum(self.widths)+self.upper.bit_count(), 129)
        self.assertEqual(self.upper, (255 << 50) | (1314 << 58))
        lows = (467048821110136, 644843, 972468, 1608056)
        for shifts in product((0, 11), repeat=4):
            readings = [self.adaptive[i] if k else self.paired[i] for i, k in enumerate(shifts)]
            self.assertEqual(readings[0] & self.upper, (128 << 50) | (1058 << 58))
            for i, (k, width) in enumerate(zip(shifts, self.widths, strict=True)):
                self.assertEqual(readings[i], self.paired[i]+k)
                self.assertEqual(readings[i] % (1 << width), lows[i]+k)

    def completions(self, steady, residues, values=(), lo=0, hi=EARLY):
        """Lift each cost and intersect the allowed intervals for the same early count."""
        i = len(values)
        if i == 4:
            validate(values, lo, steady)
            validate(values, hi, steady)
            yield values, lo, hi
            return
        if i:
            base = values[-1]+(STEADY[i]-STEADY[i-1])*steady
            scale, size = 11, 1
        else:
            base = STEADY[0]*steady
            scale, size = WIDTH[0], POINTS
        for x in lifts(base+scale*lo+size*LOW, base+scale*hi+size*HIGH,
                       residues[i], self.widths[i]):
            lower = max(lo, (x-base-size*HIGH+scale-1)//scale)
            upper = min(hi, (x-base-size*LOW)//scale)
            if lower <= upper:
                yield from self.completions(steady, residues, values+(x,), lower, upper)

    def test_split_uniqueness_and_upper_deletions(self):
        # Enumerate the steady count directly, independently of the Lean block index.
        for clock in (self.paired[0], self.adaptive[0]):
            seen, first, matches, omitted = 0, [], [], set()
            for steady in range(VISITS+1):
                base = STEADY[0]*steady
                for x in lifts(base+POINTS*LOW, base+WIDTH[0]*EARLY+POINTS*HIGH,
                               TARGET[0], self.widths[0]):
                    seen += 1
                    diff = ((clock-TARGET[0]+x) ^ clock) & self.upper
                    if diff.bit_count() > 1:
                        continue
                    if not diff:
                        first.append((x, steady))
                    for values, lo, hi in self.completions(steady, TARGET):
                        if values[0] != x:
                            continue
                        self.assertTrue(agrees(values, self.widths))
                        if diff:
                            omitted.add(diff.bit_length()-1)
                        else:
                            matches.append((values, steady, lo, hi))
            self.assertEqual(seen, 39343)
            self.assertEqual(first, [(TARGET[0], 7926)])
            self.assertEqual(matches, [(TARGET, 7926, 0, 442263)])
            self.assertEqual(omitted, set(self.positions))

    def test_low_deletions(self):
        # For each omitted low bit, flip just that bit of the observed clock.
        # Even keeping the steady count fixed admits an alternative tuple.
        masks = [(1 << width)-1 for width in self.widths]
        masks[0] |= self.upper

        def differences(clocks, values):
            return [((clock-target+value) ^ clock) & mask
                    for clock, target, value, mask in zip(clocks, TARGET, values, masks, strict=True)]

        for clocks in (self.paired, self.adaptive):
            for i, width in enumerate(self.widths):
                for bit in range(width):
                    residues = list(TARGET)
                    residues[i] += (clocks[i] ^ (1 << bit))-clocks[i]
                    choices = self.completions(7926, residues)
                    expected = [0]*4
                    expected[i] = 1 << bit
                    self.assertTrue(any(differences(clocks, values) == expected
                                        for values, _, _ in choices), (i, bit))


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
