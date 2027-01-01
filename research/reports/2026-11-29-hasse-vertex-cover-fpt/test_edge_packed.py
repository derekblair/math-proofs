"""Exercise both packed projections and their alignment to the Lean inputs."""
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

import check_edge_packed as packed
from check_edge_certificates import geometric as full_geometric
from check_interpolation import at


class PackedTests(TestCase):
    def test_stride_sums(self):
        for p in ((-7,), (-6, 4, -1), (2, -5, 0, 5, 12, -1, 1)):
            for a in (-5, 0, 12):
                for n in range(16):
                    self.assertEqual(packed.stride_sum(p, a, n),
                                     sum(at(p, a+2*i) for i in range(n)))

    def test_short_and_whole_blocks(self):
        p = (9, -3, 5)
        q = 1 << 16
        for block in (2, 6, 8):
            for size in range(4*block+1):
                exact = sum(at(p, 2+i)*q**i for i in range(size))
                self.assertEqual(packed.interval(p, 2, 2+size, q, block), exact % (q*q-1))

    def test_signed_seed_against_full_shift(self):
        p = (4, -5, 1, -2, 0, 12, -3)
        for block in (1, 3, 16, packed.BLOCK):
            for width in (1, 5, 33):
                exact = full_geometric(p, 2, block, width)
                q = 1 << width
                self.assertEqual(packed.segment(p, 2, block, 1, q), exact % (q*q-1))

    def test_nonexact_division(self):
        with patch.object(packed, "top", return_value=8**2+1), self.assertRaises(AssertionError):
            packed.geometric([1], [1], 8, 2)

    def test_both_projections_are_required(self):
        q = 128
        for error, check in ((q-1, "alternating"), (q+1, "sum")):
            with self.subTest(error=error), patch.object(packed, "geometric", return_value=1+error), \
                    self.assertRaisesRegex(AssertionError, check):
                packed.segment((1,), 2, 1, 1, q)

    def test_unused_seed_corruption(self):
        # A single short block only consumes its first seed. Check the
        # higher differences even when the block sum would still match.
        with patch.object(packed, "geometric", side_effect=[2, 3, 5]), \
                self.assertRaisesRegex(AssertionError, "sum"):
            packed.segment((0, 1, 0), 2, 1, 1, 32)

    def test_wrong_origin_after_odd_prefix(self):
        segment = packed.segment
        def shifted(p, a, block, n, q):
            return segment(p, a + (n > 1), block, n, q)
        with patch.object(packed, "segment", shifted), self.assertRaises(AssertionError):
            packed.interval((1, 1), 2, 13, 128, 4)

    def test_wrong_cut(self):
        job = ((1, 2, 3), 2, packed.END)
        with patch.object(packed, "bounds", return_value=(2, packed.STEP+1)), \
                self.assertRaises(AssertionError):
            next(packed.slices(job))

    def test_definitions(self):
        packed.check_sources()

    def test_reject_changed_definitions_with_original_in_comment(self):
        read = Path.read_text
        for module, before, after in (
                ("GridGeometric", "w*B", "w+B"),
                ("EdgePositive", "probe 8", "probe 7"),
                ("EdgeSingleCosts", "60555269", "60555268"),
                ("EdgeSlices", "B*(a : ℤ)", "B+(a : ℤ)"),
                ("EdgeSlices", "s+r", "s+r+1"),
                ("EdgeSlices", "3784704", "3784705"),
                ("GridBitLoop", "update xs", "xs"),
                ("EdgeBlock252", "213 B 7", "213 B 6")):
            def alter(path, **kwargs):
                text = read(path, **kwargs)
                if path.stem != "Hasse"+module:
                    return text
                return text.replace(before, after) + "\n/- " + text + " -/\n"
            with self.subTest(module=module, before=before), patch.object(Path, "read_text", alter), \
                    self.assertRaises(AssertionError):
                packed.check_sources()


class TerminalTests(TestCase):
    def test_binomial_recurrence(self):
        import check_edge_last as last
        # Basis terms can exceed a single field. Equality holds for the
        # unsigned weighted sum even when extracting fields would fail.
        for p in ((7,), (1, -3, -2, 9), (-8, -2, 3, 0, 0, -2, 1)):
            for width in (1, 7, 33, 213):
                for n in (1, 2, 7, 31):
                    kernels = last.basis(width, n, len(p)-1)
                    self.assertEqual(last.value(p, -4, kernels), full_geometric(p, -4, n, width))

    def test_direct_odd_lengths(self):
        from check_edge_last import direct
        p = (13, 7, 2)
        for length in range(1, 33):
            expected = sum(at(p, i) << (13*i) for i in range(length))
            self.assertEqual(direct(p, 0, 13, length), expected)
        for p in ((-1,), (1 << 13,)):
            with self.assertRaises(AssertionError):
                direct(p, 0, 13, 1)

    def test_last_word_is_required(self):
        import check_edge_last as last
        with patch.object(last, "gmp_sum", return_value=(8, 1)), self.assertRaises(AssertionError):
            last.count((1,), 0, 8, 1, 4)
        with patch.object(last, "value", return_value=3), self.assertRaises(AssertionError):
            last.count((1,), 0, 3, 1, 4)

    def test_unaligned_counts(self):
        from check_edge_last import count
        from check_grid_absolute import gmp_ops
        try:
            gmp_ops()
        except (OSError, RuntimeError):
            self.skipTest("requires Linux libgmp")
        for p in ((1,), (0, 1), (11, -3, 2), (7, 0, 1, 0, 5, -4, 1)):
            for block in (3, 8, 23):
                for n in range(1, 4*block+1):
                    values = [at(p, i) for i in range(4, 4+n)]
                    width = max(values).bit_length()
                    r = n % block
                    expected = tuple(sum(v.bit_count() for v in part) for part in (values[:r], values[r:]))
                    self.assertEqual(count(p, 4, 4+n, width, block), expected)
