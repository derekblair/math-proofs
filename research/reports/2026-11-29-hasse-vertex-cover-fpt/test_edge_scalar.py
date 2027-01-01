"""Cross-check scalar recurrence, including corrupted endpoint returns."""
from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
from unittest import TestCase, main, skipUnless
from unittest.mock import patch

import check_edge_scalar as scalar
from check_edge_certificates import ordered, read
from check_edge_inspections import BASE, visits
from check_edge_tails import END, decode
from check_interpolation import at


class ScalarTests(TestCase):
    def test_orientations(self):
        # Compare all interpolations and multiplicities with the packed codes.
        weights = scalar.polynomials()
        self.assertEqual(weights, scalar.Counter(decode(x) for _, _, x in visits(BASE)))
        self.assertEqual(len(weights), 16682)
        self.assertEqual(sum(w for p, w in weights.items() if len(p) <= 2), 366)

    def test_reconcile(self):
        # A small fixture checks inclusion of the prefix and repeated jobs.
        rows = [[((1, 0, 1), 2, END)]*2]
        prices = {(1, 0, 1): [0]+[1]*16, (1,): [2961841881949], (-1, 0, -1): [149623119873982]}
        weights = scalar.Counter({(1, 0, 1): 2, (1,): 1, (-1, 0, -1): 1})
        with patch.object(scalar, "ordered", return_value=rows), \
                patch.object(scalar, "read", return_value={rows[0][0]: [1]*16}), \
                patch.object(scalar, "compare") as compare, redirect_stdout(StringIO()):
            # The slices agree, but the total must still be checked.
            with self.assertRaises(AssertionError):
                scalar.reconcile(weights, prices)
            compare.assert_called_once()
            prices[(1, 0, 1)][-1] += 1
            with self.assertRaises(AssertionError):
                scalar.reconcile(weights, prices)
            compare.assert_called_once()

    def test_endpoint_corruption(self):
        def bad(degree, width, length, row):
            row[-1] ^= 1
            return 5

        with self.assertRaises(AssertionError):
            scalar.count(bad, (1, 1), [0, 5])
        with self.assertRaises(AssertionError):
            scalar.count(bad, (1 << 255,), [0, 1])

    @skipUnless(os.environ.get("HASSE_SCALAR_LIB"), "compiled scalar library")
    def test_native(self):
        scan = scalar.load(Path(os.environ["HASSE_SCALAR_LIB"]))
        scalar.short(scan)
        for degree in range(7):
            for width in range(1, 5):
                high = 1 << (64*width-2)
                for value in [0, -1, 1, high-1, -high]:
                    p = (value,) + tuple((-1)**i*(1 << (32+i)) for i in range(degree))
                    cuts = [0, 1, 7, 18]
                    got = scalar.count(scan, p, cuts)
                    want = [sum(scalar.cost(at(p, t)) for t in range(a, b))
                            for a, b in zip(cuts, cuts[1:])]
                    self.assertEqual(got, want)

    @skipUnless(os.environ.get("HASSE_SCALAR_LIB"), "compiled scalar library")
    def test_last_group(self):
        rows = ordered()
        (job,) = rows[252]
        actual = scalar.compute(scalar.load(Path(os.environ["HASSE_SCALAR_LIB"])), job[0])
        self.assertEqual(actual, [0]+read(rows)[job])
        self.assertEqual(sum(actual), 6150368727)


if __name__ == "__main__":
    main()
