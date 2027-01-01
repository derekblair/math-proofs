"""Check the signed batch calculation independently of submitted prices."""
from collections import Counter
from unittest import TestCase
from unittest.mock import patch

from check_edge_join import BASE, END, N, at, negate, normalized, price, signed_rows, visits


class JoinTests(TestCase):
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
