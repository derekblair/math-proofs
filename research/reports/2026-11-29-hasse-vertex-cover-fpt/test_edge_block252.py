"""Check that the last certificate group reuses the same degree-six job."""
from pathlib import Path
import re
from unittest import TestCase
from unittest.mock import patch

import check_edge_certificates as cert


class BlockTests(TestCase):
    def setUp(self):
        self.job = ((0, 0, 0, -1606078125, 247898272500000, -96383658412800000,
                     208971104256000000), 2, 60555268)
        self.rows = [[] for _ in range(256)]
        self.rows[252].append(self.job)
        self.source = (cert.HERE / cert.filename(63)).read_text()
        word, = re.findall(r"0x([0-9a-f]{116})⟩", self.source)
        self.parts = cert.unpack(int(word, 16))

    def test_reuse(self):
        self.assertEqual(cert.group_source(63, self.rows, {self.job: self.parts}), self.source)
        self.assertIn("Block252.sum_eq 16", self.source)
        self.assertIn("Block252.total.trans", self.source)
        self.assertNotIn("fin_cases", self.source)
        self.assertIn("theorem span63 : Span 252 4 6150368727", self.source)

    def test_local_fit(self):
        coeffs, start, end = self.job
        code = 8 * cert.at(coeffs, cert.BASE)
        cert.check_fit(code, self.job)
        for bad in ((coeffs, 1, end), (coeffs, start, end-1), (coeffs[::-1], start, end)):
            with self.assertRaises(AssertionError):
                cert.check_fit(code, bad)
        # Both endpoints are positive but one Horner suffix at 2 is negative.
        p = (9, -4, 1)
        with self.assertRaises(AssertionError):
            cert.check_fit(cert.at(p, cert.BASE), (p, 2, end))
        # This scale preserves the code identity but exceeds the endpoint bound.
        with self.assertRaises(AssertionError):
            cert.check_fit(code << 100, self.job)

    def test_job_identity(self):
        p, lo, hi = self.job
        for wrong in ((p[::-1], lo, hi), (p, lo+1, hi), (p, lo, hi-1)):
            with self.assertRaises(AssertionError):
                cert.check_block252(wrong, self.parts)
        self.rows[252], self.rows[253] = self.rows[253], self.rows[252]
        with self.assertRaises(AssertionError):
            cert.group_source(63, self.rows, {self.job: self.parts})

    def test_independent_entries(self):
        original = Path.read_text
        def alter(path):
            text = original(path)
            return text.replace("slice 1 = 361693418", "slice 1 = 361693419")
        with patch.object(Path, "read_text", alter), self.assertRaises(AssertionError):
            cert.check_block252(self.job, self.parts)
