"""Check the reverse audit without issuing native work or counting predictions."""
from hashlib import sha256
from unittest import TestCase
from unittest.mock import patch

import check_probe_history as history


class HistoryTests(TestCase):
    def test_logged_groups(self):
        end = max(history.BASES)
        groups = list(history.sample_groups(end))
        self.assertEqual(groups[0], list(range(0, 196, 4)))
        self.assertEqual(groups[1], [1, 2, 3])
        self.assertEqual([p for group in groups[1:] for p in group], history.LATER[:end])
        hashes = history.published()
        replies = history.samples(end, hashes)
        self.assertEqual(sum(map(len, replies.values())), 49*32+end*56)
        with self.assertRaises(AssertionError):
            history.samples(end, set())

    def test_altered_fields(self):
        original = history.cuts
        def change(p, count):
            for pos, fields in original(p, count):
                if p == 15:
                    fields = (*fields[:-1], fields[-1]+1)
                yield pos, fields
        with patch.object(history, "cuts", change), self.assertRaises(AssertionError):
            history.samples(12, history.published())

    def test_final_runs(self):
        hashes = history.published()
        final = list(history.final_interiors(hashes))
        self.assertEqual([len(runs) for a, b, runs in final], [1, 2149, 1, 2149])
        original = history.clipped
        def change(offset, length):
            for word, size in original(offset, length):
                yield (793 if word == 923 else word), size
        with patch.object(history, "clipped", change), self.assertRaises(AssertionError):
            list(history.final_interiors(hashes))

    def test_restore(self):
        rows = [b"1 4 a\n", b"12 14 b\n"]
        for a, b in ((0, 1), (3, 7), (4, 7), (6, 12), (8, 15), (18, 19)):
            with self.assertRaises(AssertionError):
                history.restore(rows, a, b, "sample", [(793, b-a)])
        with self.assertRaises(AssertionError):
            history.restore(rows, 6, 8, "sample", [(793, 1)])
        history.restore(rows, 6, 8, "sample", [(793, 2)])
        self.assertEqual(rows[1], b"6 8 sample-interior T1:793*2/0\n")
        with self.assertRaises(AssertionError):
            history.restore(rows, 6, 8, "sample", [(793, 2)])

    def test_stops(self):
        rows = [b"1 4 a\n", b"6 8 b\n", b"12 14 c\n"]
        expected = [(2, 5, sha256(b"".join(rows[:2])).hexdigest()),
                    (3, 8, sha256(b"".join(rows)).hexdigest())]
        history.compare(rows, (10, 15), expected)
        for broken in (rows[::-1], rows[:2], [rows[0], b"6 8 B\n", rows[2]], rows*2):
            with self.assertRaises(AssertionError):
                history.compare(broken, (10, 15), expected)
        for index in (0, 1):
            for field in (0, 1, 2):
                wrong = [list(row) for row in expected]
                wrong[index][field] = 0
                with self.assertRaises(AssertionError):
                    history.compare(rows, (10, 15), wrong)
