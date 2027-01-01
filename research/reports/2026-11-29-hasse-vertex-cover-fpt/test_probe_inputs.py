"""Exercise the reconstructed caller inputs without starting any native reads."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

import check_probe_history as history
import check_probe_inputs as inputs
from check_probe_resume import BASES, LATER


class ProbeInputs(TestCase):
    def test_round_trip(self):
        end = max(BASES)
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()) as output:
            root = Path(tmp)/"history"
            inputs.save(root, end)
            paths = {p.stem: p for p in root.iterdir()}
            self.assertEqual(set(paths), {"point", "copy", "product196", "product197", "initial", "later"})
            for path in paths.values():
                self.assertEqual(path.suffix, ".predicted")
                self.assertIn(sha256(path.read_bytes()).hexdigest()+" "+path.name, output.getvalue())
            replies = history.samples(end, history.published())
            first = history.logged_samples(replies, [paths["initial"]], initial=True)
            later = history.logged_samples(replies, [paths["later"]])
            self.assertEqual(list(first), list(range(0, 196, 4)))
            self.assertEqual(list(later), LATER[:end])
            point = history.point_logs(end, point=paths["point"], copy=paths["copy"],
                                       products=[paths["product196"], paths["product197"]])
            self.assertEqual(point, history.point_logs(end))
            with self.assertRaises(FileExistsError):
                inputs.save(root, end)

    def test_first_complete_checkpoint(self):
        data = inputs.reconstruct(81)
        later = data["later"].splitlines(keepends=True)
        self.assertEqual(len(later), 81*56)
        self.assertEqual(int(later[-1].split()[1]), 107)
        self.assertIn(sha256(b"".join(later[:3*56])).hexdigest(), history.published())
        self.assertEqual(len(data["initial"].splitlines()), 49*32)
        for bad in (80, max(BASES)+1):
            with self.assertRaises(ValueError):
                inputs.reconstruct(bad)

    def test_changed_output_record(self):
        # Damaged serialization must fail even when the predicted fields pass.
        original = inputs.record

        def wrong(key, fields):
            line = original(key, fields)
            return line+" " if key[:2] == (107, 55) else line

        with TemporaryDirectory() as tmp, patch.object(inputs, "record", wrong):
            dest = Path(tmp)/"history"
            with self.assertRaises(AssertionError):
                inputs.save(dest, 81)
            self.assertFalse(dest.exists())

    def test_unpublished_inputs(self):
        text = history.VERIFY.read_text()
        data = inputs.reconstruct(81)
        for name in ("point", "copy", "product197", "initial"):
            digest = sha256(data[name]).hexdigest()
            with self.subTest(name=name), patch.object(history, "VERIFY") as verify:
                verify.read_text.return_value = text.replace(digest, digest[::-1])
                with self.assertRaises(AssertionError):
                    inputs.reconstruct(81)
