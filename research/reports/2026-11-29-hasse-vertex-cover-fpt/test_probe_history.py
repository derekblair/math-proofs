"""Check the reverse audit without issuing native work or counting predictions."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import Mock, patch

import check_probe_history as history


class HistoryTests(TestCase):
    def test_published_destinations(self):
        from check_probe_resume import BASES, check_destination
        for end, stops in BASES.items():
            for full, (gaps, count, digest) in enumerate(stops):
                check_destination(end, full, gaps, count, digest)
                for corrupted in ((gaps+1, count, digest), (gaps, count-1, digest),
                                  (gaps, count, digest[::-1]), stops[1-full]):
                    with self.assertRaises(ValueError):
                        check_destination(end, full, *corrupted)

    def test_reject_before_writing(self):
        from check_probe_resume import BASES, resume
        # Tiny synthetic complement with an interior before the first stop.
        before = b"1 4 outside a\n"
        gap = b"6 8 sample-interior T1:793*2/0\n"
        after = b"12 14 outside c\n"

        def stops(extra, n):
            return tuple((data.count(b"\n"), n+i, sha256(data).hexdigest())
                         for i, data in enumerate((before+extra, before+extra+after)))

        with TemporaryDirectory() as work, redirect_stdout(StringIO()), \
                patch.dict(BASES, {72: stops(gap, 5)}, clear=True), \
                patch("check_probe_resume.batch", return_value=([(6, 8)], (0, 0, 2))), \
                patch("check_probe_resume.check", return_value=(907, 0)):
            stream, out = Path(work)/"start", Path(work)/"end"
            stream.write_bytes(before+gap+after)
            for i in (0, 1):
                wrong = list(stops(b"", 7))
                wrong[i] = stops(b"", 8)[i]
                BASES[73] = wrong
                with self.assertRaises(ValueError):
                    resume(stream, [], 73, out, first=72)
                self.assertFalse(out.exists())
            del BASES[73]
            resume(stream, [], 73, out, first=72)
            self.assertEqual(out.read_bytes(), before+after)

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

    @staticmethod
    def log_bytes(replies, probes):
        rows = []
        for p in probes:
            for j, (a, b, phase, fields) in enumerate(replies[p]):
                tag = p if p % 4 else p//4
                rows.append(history.record((tag, j, a, b), (b-a, phase, 793, *fields)))
        return ("\n".join(rows)+"\n").encode("ascii")

    def test_logged_initial(self):
        replies = history.samples(3, history.published())
        chunks = [Mock(read_bytes=Mock(return_value=self.log_bytes(replies, group)))
                  for group in (range(0, 40, 4), range(40, 196, 4))]
        entries = history.logged_samples(replies, chunks, initial=True)
        self.assertEqual(list(entries), list(range(0, 196, 4)))
        for logs in (chunks[:1], chunks[1:], chunks[::-1], chunks*2):
            with self.assertRaises(AssertionError):
                history.logged_samples(replies, logs, initial=True)

    def test_logged_subset(self):
        replies = history.samples(6, history.published())
        raw = self.log_bytes(replies, [1, 5, 7])
        path = Mock()
        path.read_bytes.return_value = raw
        entries = history.logged_samples(replies, [path])
        self.assertEqual(list(entries), [1, 5, 7])
        self.assertEqual(list(entries[7][-1][-1]), list(replies[7][-1][-1]))
        for bad in (raw[:-1], raw+b"\n", raw.replace(b"Division ", b"Division  ", 1),
                    raw.replace(b" 793 ", b" 793 0 ", 1), raw.replace(b" 793 ", b" 794 ", 1),
                    raw[:-1]+b"0\n", self.log_bytes(replies, [1, 5]),
                    self.log_bytes(replies, [5, 1, 7]), self.log_bytes(replies, [1, 1, 7])):
            path.read_bytes.return_value = bad
            with self.assertRaises((AssertionError, ValueError)):
                history.logged_samples(replies, [path])

    def test_named_receipts(self):
        text = history.VERIFY.read_text()
        end = max(history.BASES)
        native, tables = history.receipt_tables(text, end)
        self.assertEqual(list(tables), list(range(66, end+1)))
        self.assertEqual(list(native), history.LATER[65:end])
        hashes = history.published(text)
        history.samples(end, hashes, native)
        # Swapping digests leaves the old set of published hashes unchanged.
        a, b = (native[p].split("`")[1] for p in (87, 89))
        swapped = text.replace(a, "SWAP").replace(b, a).replace("SWAP", b)
        self.assertEqual(history.published(swapped), hashes)
        wrong, _ = history.receipt_tables(swapped, end)
        with self.assertRaises(AssertionError):
            history.samples(end, hashes, wrong)

    def test_copy_receipts(self):
        text = history.VERIFY.read_text()
        rows = history.completed_copy()
        table = history.copy_table(text, rows)
        self.assertEqual(len(table), 2)
        for name in ("Native fork", "Native restores", "Complete copy"):
            with self.assertRaises(AssertionError):
                history.copy_table(text.replace("| "+name+" |", "| Wrong |"), rows)
        with patch("check_point_copy.record", return_value="bad"), self.assertRaises(AssertionError):
            history.completed_copy()

    def test_product_receipts(self):
        text = history.VERIFY.read_text()
        end = max(history.BASES)
        tables = history.product_tables(text, end)
        published = history.product.PUBLISHED
        self.assertEqual(list(tables), [n for n, _ in published.values()])
        for p, (n, digest) in published.items():
            self.assertNotIn(p, history.product.completed(n-1))
            self.assertEqual(len(history.product.completed(n)[p]), history.product.PARTS)
            heading = f"Product probe {p} at restart {n}"
            for broken in (text.replace(digest, digest[::-1]), text.replace(heading, "Wrong"),
                           text.replace(tables[n][0], ""), text+"\n### "+heading+"\n"):
                with self.assertRaises(AssertionError):
                    history.product_tables(broken, end)
            with patch.dict(published, {p: (n, digest[::-1])}), self.assertRaises(AssertionError):
                history.product.completed(n)

    def test_saved_point_operations(self):
        def log(rows):
            return Mock(read_bytes=Mock(return_value=b"".join(rows)))

        move, copy, scans = history.point_logs(81)
        logs = dict(point=log(move), copy=log(copy))
        self.assertEqual(history.point_logs(81, **logs), (move, copy, scans))
        with self.assertRaises(AssertionError):
            history.point_logs(77, **logs)
        for name, rows in (("point", move), ("copy", copy)):
            for bad in (rows[::-1], rows[1:], rows*2, [rows[0][:-1], *rows[1:]]):
                with self.assertRaises(AssertionError):
                    history.point_logs(81, **{name: log(bad)})

    def test_saved_products_at_checkpoint(self):
        logs = [Mock(read_bytes=Mock(return_value="".join(history.product.expected(p)).encode("ascii")))
                for p in history.product.PROBES]
        for end, selected in ((79, logs[:1]), (80, logs[:1]), (81, logs)):
            self.assertEqual(history.point_logs(end, products=selected), history.point_logs(end))
        for end, bad in ((78, logs[:1]), (79, logs), (81, logs[:1]), (81, logs[::-1]),
                         (81, logs[:1]*2), (81, [])):
            with self.assertRaises(AssertionError):
                history.point_logs(end, products=bad)
        logs[1].read_bytes.return_value = logs[1].read_bytes()[:-1]
        with self.assertRaises(AssertionError):
            history.point_logs(81, products=logs)

    def test_copy_boundary(self):
        text = history.VERIFY.read_text()
        # Simulate the switch one checkpoint earlier to test both sides
        # without requiring a particular successor to have been published.
        start = text.index("### Probe 103 and restart 78\n")
        section = text[start:text.index("\n### ", start+1)]
        with patch.object(history, "COPY_RESTART", 77):
            with self.assertRaises(AssertionError):
                history.receipt_tables(text, 78)
            copied = section.replace("| Combined,", "| With copy,")
            _, tables = history.receipt_tables(text.replace(section, copied), 78)
            self.assertTrue(all(row.startswith("| With copy,") for row in tables[78]))
            with self.assertRaises(AssertionError):
                history.receipt_tables(text.replace(section, copied + "| Combined, duplicate |\n"), 78)

    def test_product_boundary(self):
        text = history.VERIFY.read_text()
        start = text.index("### Probe 107 and restart 81\n")
        section = text[start:text.index("\n### ", start+1)]
        # Move the changeover back by one. Neither a copy-only stop nor
        # a duplicate product pair should satisfy the new receipt format.
        with patch.object(history, "PRODUCT_RESTART", 80):
            with self.assertRaises(AssertionError):
                history.receipt_tables(text, 81)
            with_products = section.replace("| With copy,", "| With product,")
            _, tables = history.receipt_tables(text.replace(section, with_products), 81)
            self.assertTrue(all(row.startswith("| With product,") for row in tables[81]))
            for damaged in (with_products.replace("| With product,", "| With copy,", 1),
                            with_products + tables[81][0] + "\n"):
                with self.assertRaises(AssertionError):
                    history.receipt_tables(text.replace(section, damaged), 81)

    def test_wrong_section_or_stop(self):
        text = history.VERIFY.read_text()
        start = text.index("### Probe 89 and restart 67\n")
        section = text[start:text.index("\n### ", start+1)]
        rows = [line for line in section.splitlines() if line.startswith("| Probe-only,")]
        for broken in (section+section, section.replace("Probe 89", "Probe 91"),
                       section.replace(rows[0], rows[1]), section.replace(rows[1], ""),
                       section.replace(rows[0], rows[0]+"\n"+rows[0])):
            with self.assertRaises(AssertionError):
                history.receipt_tables(text.replace(section, broken), 67)
        with self.assertRaises(AssertionError):
            history.receipt_tables(text, 65)

    def test_combined_receipts(self):
        from check_paired_index import Index
        from check_zero_union import LEFT, RIGHT, START, W, outside
        zero = [(39,8,LEFT), (5,0,1), (39,0,W), (5,0,1), (39,8,W),
                (5,0,1), (39,0,W), (5,0,1), (6,0,1)]
        move = [(39,0,1), (33,0,W), (5,0,1), (33,0,W), (5,0,1)]
        tail = [(199,0,1), (168,0,W-1), (5,0,1)] + [(33,0,W-1), (39,0,1), (5,0,1)]*2
        point = 2*W+3
        end = RIGHT+1+point+3*(W+1)
        rows = [outside(START, RIGHT, zero), outside(RIGHT+1, end, move+tail),
                outside(end+1, end+5, [(8,0,4)])]
        first = outside(RIGHT+1+point, end, tail)
        traces = []
        for full in (False, True):
            index = Index()
            for x, y, n in [(7,0,START), *zero, (9,0,1), *move, *tail]:
                index.repeat(n, x, y)
            if full:
                index.repeat(1, 7)
                index.repeat(4, 8)
            traces.append(index)
        base = [(2+i, START+1+i, sha256(b"".join(rows[:2+i])).hexdigest()) for i in (0, 1)]
        stops = [(RIGHT+1+point, 1, sha256(first).hexdigest()),
                 (RIGHT+2+point, 2, sha256(first+rows[2]).hexdigest())]
        expected = list(history.stop_rows("Combined", stops))
        with patch.dict(history.BASES, {66: base}), \
                patch.object(history, "paired_index", side_effect=lambda full: traces[full]):
            history.compare_combined(rows, 66, point, expected)
            copied = [(end, 0, sha256(b"").hexdigest()), (end+1, 1, sha256(rows[2]).hexdigest())]
            table = list(history.stop_rows("With copy", copied))
            history.compare_combined(rows, 66, point, table, copy=3*(W+1))
            for wrong in (expected, table[::-1], table[:1]):
                with self.assertRaises(AssertionError):
                    history.compare_combined(rows, 66, point, wrong, copy=3*(W+1))
            for i in (0, 1):
                for field in (0, 1, 2):
                    wrong = [list(stop) for stop in stops]
                    wrong[i][field] = stops[1-i][field]
                    with self.assertRaises(AssertionError):
                        history.compare_combined(rows, 66, point, list(history.stop_rows("Combined", wrong)))
            for damaged in (expected[::-1], expected[:1], expected*2):
                with self.assertRaises(AssertionError):
                    history.compare_combined(rows, 66, point, damaged)
            with self.assertRaises(AssertionError):
                history.compare_combined(rows, 66, point-1, expected)

    def test_altered_fields(self):
        original = history.cuts
        def change(p, count):
            for pos, fields in original(p, count):
                if p == 15:
                    fields = (*fields[:-1], fields[-1]+1)
                yield pos, fields
        with patch.object(history, "cuts", change), self.assertRaises(AssertionError):
            history.samples(12, history.published())

    @staticmethod
    def final_logs():
        parts = []
        for group in ((0, 1), (2,), (3,)):
            lines = []
            for k in group:
                r = history.probe(k)
                for j in range(history.PARTS):
                    a, b = r.cut(j), r.cut(j+1)
                    lines.append(history.record((r.p, j, a, b), (b-a, r.scan, 793, *r.shape(b))))
                offset = (r.split-history.ENTRY) % history.FINAL.stride
                tail = history.clipped(offset, r.right-r.split) if r.split < r.right else ()
                words = [w for w, n in tail for _ in range(n)]
                lines.append(" ".join(map(str, ("Suffix", r.p, r.split, r.right, *words))))
            parts.append(Mock(read_bytes=Mock(return_value=("\n".join(lines)+"\n").encode("ascii"))))
        return parts

    def test_saved_final(self):
        hashes = history.published()
        expected = list(history.final_interiors(hashes))
        paths = self.final_logs()
        self.assertEqual(history.logged_final(paths, hashes, expected), (expected, 8638))
        damaged = paths[2].read_bytes()[:-4]+b"999\n"
        paths[2].read_bytes.return_value = damaged
        with self.assertRaises(AssertionError):
            history.logged_final(paths, hashes | {sha256(damaged).hexdigest()}, expected)

    def test_final_file_boundaries(self):
        hashes = history.published()
        paths = self.final_logs()
        with self.assertRaises(ValueError):
            history.logged_final(paths[:-1], hashes, [])
        with self.assertRaises(AssertionError):
            history.logged_final(paths[::-1], hashes, [])
        with self.assertRaises(AssertionError):
            history.logged_final(paths, set(), [])
        for wrong in (paths[0].read_bytes().rstrip(), paths[0].read_bytes().replace(b"\n", b"\r\n")):
            paths[0].read_bytes.return_value = wrong
            with self.assertRaises(AssertionError):
                history.logged_final(paths, hashes | {sha256(wrong).hexdigest()}, [])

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
