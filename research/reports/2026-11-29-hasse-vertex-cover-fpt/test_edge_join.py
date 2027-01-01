"""Check the signed batch calculation independently of submitted prices."""
from collections import Counter
from itertools import product
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from check_edge_join import (BASE, END, N, at, cancel, check_cancellation, check_columns,
                             data_rows, negate,
                             normalized, price, signed_depth, signed_rows, visits)


class JoinTests(TestCase):
    def test_take_first_in_suffix(self):
        codes = [-7, 7, 10, 7]
        self.assertEqual(cancel(codes, False), ([-7], [10, 7], 4))
        self.assertEqual(cancel(codes, True), ([-7], [10, 7], 1))

    def test_arbitrary_order_preserves_prices(self):
        # The two policies need not partition unrelated inputs identically.
        self.assertNotEqual(cancel([7, -7], True)[:2], cancel([7, -7], False)[:2])
        for codes in product((-2, -1, 0, 1, 2), repeat=5):
            pairs, singles, _ = cancel(codes, True)
            self.assertEqual(Counter(codes), Counter(singles) + Counter(pairs)
                             + Counter(-x for x in pairs))

    def test_reject_changed_orientation(self):
        # Opposite orientations give the same depth and charge.
        x = BASE**2+1
        with patch("check_edge_join.mask_batches", return_value=[[x, -x]]), \
                self.assertRaises(AssertionError):
            check_cancellation([[]], [[1, N//2, 0]])

    def test_signed_carry_and_height(self):
        # Decode the last carry as -1. Only even inputs have depth one.
        self.assertEqual(signed_depth(-(BASE**5+2)), (N+1)//2)
        for x in (BASE**6, -(1 << 318)):
            with self.assertRaises(AssertionError):
                signed_depth(x)

    def test_reject_wrong_clipped_result(self):
        with patch("check_edge_join.dyadic", return_value=1), self.assertRaises(AssertionError):
            signed_depth(-(BASE**2+1))

    def test_orientations(self):
        rows = signed_rows()
        self.assertEqual(len(rows), 256)
        for t in (0, 1, 21):
            observed = Counter((sum(1 << i for i in cols if i is not None)//4, x)
                               for _, cols, x in visits(t))
            computed = Counter()
            for i, row in enumerate(rows):
                for p, copies in row.items():
                    computed[i, at(p, t)] += copies
            self.assertEqual(computed, observed)

    def test_swapped_orientations_within_batch(self):
        # Moving the augmented row reverses the sign. Swapping the two
        # codes keeps every batch multiplicity and every price unchanged.
        coded = {(qs, ps): x for qs, ps, x in visits(BASE)}
        left, right = ((0, 1), (0, None)), ((1, 0), (0, None))
        self.assertNotEqual(coded[left], 0)
        self.assertEqual(coded[left], -coded[right])
        coded[left], coded[right] = coded[right], coded[left]
        bad = ((qs, ps, x) for (qs, ps), x in coded.items())
        with patch("check_edge_join.visits", return_value=bad), self.assertRaises(AssertionError):
            signed_rows()

    def test_signed_pair_and_repeated_job(self):
        # t²+1 has valuation one for odd t and zero for even t.
        p = (1, 0, 1)
        job = normalized(p)
        row = Counter({p: 2, (2, 0, 2): 1, negate(p): 1, (1,): 1, (-1,): 1})
        visit, tails, positive, total = price(row, [job, job], {job: [17, 23]})
        self.assertEqual(visit[:4], [6, 0, 40, 2])
        self.assertEqual(visit[8:], [2, 322*N])
        self.assertEqual(tails, [1, N//2, 2, 0, 0, 2*N*(END**2+1).bit_length()])
        self.assertEqual(positive, 80)
        self.assertEqual(total, 644*N-N//2+positive)

    def test_reject_moved_or_missing_jobs(self):
        p = (1, 0, 1)
        job = normalized(p)
        for row, jobs in (({p: 1}, []), ({p: 1}, [job, job]), ({negate(p): 1}, []),
                          ({p: 1}, [normalized((2, 0, 1))])):
            with self.subTest(row=row, jobs=jobs), self.assertRaises(AssertionError):
                price(Counter(row), jobs, {job: [10]})


class ColumnTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.visit = list(map(sum, zip(*data_rows("VisitData"), strict=True)))
        cls.tail = list(map(sum, zip(*data_rows("TailData"), strict=True)))

    def check(self):
        check_columns(self.visit, self.tail, 37278589560845, 189863551316776)

    def test_conclusions(self):
        self.check()

    def test_reject_changed_conclusions_and_schedules(self):
        read = Path.read_text
        for target, old, new in (
                ("VisitChecks", "checkBatch (16*8+", "checkBatch (16*7+"),
                ("TailChecks", "exact group12 i", "exact group13 i"),
                ("VisitChecks", "collected 5 (by", "collected 6 (by"),
                ("Signs", "negative = 7926", "negative = 7927"),
                ("TailChecks", "metric b 3) = 2074", "metric b 3) = 20740"),
                ("Remainder", "149623119873982", "149623119873983"),
                ("Exact", "edgeTail = 189863551316776", "edgeTail = 1898635513167760")):
            def change(path, **kwargs):
                text = read(path, **kwargs)
                if path.stem != "HasseEdge"+target:
                    return text
                # Leave the old literal in a comment.
                return text.replace(old, new) + "\n/- " + text + " -/\n"
            with self.subTest(target=target, old=old), patch.object(Path, "read_text", change), \
                    self.assertRaises(AssertionError):
                self.check()
