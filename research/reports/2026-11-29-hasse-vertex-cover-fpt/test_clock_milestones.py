"""Exercise the real report queue with synthetic objects and logs only."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch

import check_clock_queue as queue
from check_clock_lean import DRIVER, count_stages


class MilestoneTests(TestCase):
    @classmethod
    def setUpClass(cls):
        with redirect_stderr(StringIO()):
            cls.stages = queue.audit_stages(True)
        cls.early = cls.stages[0][1]
        cls.full = cls.stages[-1][1]

    def test_schedule(self):
        self.assertEqual(len(self.stages), 10)
        previous = self.early
        for key, audit in self.stages[1:]:
            self.assertEqual(previous.files, audit.files[:len(previous.files)])
            self.assertLess(set(previous.names), set(audit.names))
            self.assertLess(previous.minimum, audit.minimum)
            self.assertNotEqual(previous.marker, audit.marker)
            if audit != self.full:
                self.assertNotIn("edge_grids_exact", audit.source)
                groups = re.findall(r"^example : Span (\d+) 4 (\d+) := span(\d+)$", audit.source, re.M)
                expected = [p.stem[-2:] for p in audit.files if p.stem.startswith("HasseEdgeProof")]
                self.assertEqual([g for _, _, g in groups], expected)
                self.assertTrue(all(int(b) == 4*int(g) for b, _, g in groups))
                self.assertIn(f"{sum(int(n) for _, n, _ in groups)} proposed bits", audit.subtotal)
                self.assertEqual(":= positive_bits" in audit.source, key == "CountAuditpositive")
            previous = audit
        self.assertIn("example : Span 252 4 6150368727 := span63", self.stages[1][1].source)
        self.assertIn("slices 161712, 37278589560845 proposed bits", self.stages[-2][1].subtotal)
        self.assertIn("totalJobs Job.count = 37278589560845 := positive_bits", self.stages[-2][1].source)

    def test_bad_prefix(self):
        for n in (0, -1, 65, "all"):
            with self.assertRaises(ValueError):
                list(count_stages(self.early, self.full, [n]))
        with self.assertRaisesRegex(ValueError, "unexpected certificate queue"):
            list(count_stages(self.full, self.early, [1]))

    def test_full_restart(self):
        # Text placeholders exercise every receipt, never the actual compiler.
        names = dict(self.stages)
        calls = []
        owners = DRIVER["source_owners"](self.full.files)
        sources = {str(p.relative_to(queue.LEAN.parent)): queue.digest(p) for p in self.full.files}
        state = dict(compiler="fixture", flags=queue.FLAGS, packages={}, sources=sources)

        def produce(command, env, out, fd):
            path = Path(command[-1])
            name = path.stem
            calls.append(name)
            if name in names:
                audit = names[name]
                modules = {p.stem for p in audit.files}
                logs = [f"Owned {m} {str(proof).lower()} [propext] {n}"
                        for n, (m, proof) in owners.items() if m in modules]
                count = len(logs)
                proofs = sum(proof for m, proof in owners.values() if m in modules)
                logs += [f"{len(modules)} modules, {count} stored entries, {count} declarations, "
                         f"{proofs} theorem entries", f"Replay scope {count} eligible, 0 recursive companions",
                         "Axiom union [propext]"]
                requests = audit.names
            else:
                if name == "HasseEdgeExact" and calls.count(name) == 1:
                    raise InterruptedError
                logs = []
                (out / command[-2]).write_text("fixture "+name)
                requests = re.findall(r"^\s*#print axioms (\S+)", DRIVER["source"](path), re.M)
            logs.extend(f"'{n}' depends on axioms: [propext]" for n in requests)
            if name in names:
                logs.append(audit.marker)
            (out / "lean.log").write_text("\n".join(logs)+"\n")
            (out / "run.json").write_text(json.dumps(dict(command=command, exit=0)))

        with TemporaryDirectory() as tmp, patch.object(queue, "run", produce), redirect_stdout(StringIO()):
            work = Path(tmp) / "fixture"
            with self.assertRaises(InterruptedError):
                queue.queue(work, self.stages, state, {}, None)
            self.assertTrue((work / "done/CountAuditpositive/receipt.json").is_file())
            self.assertFalse((work / "done/HasseEdgeExact").exists())
            before = len(calls)
            chain = queue.queue(work, self.stages, state, {}, None, resume=True)
            self.assertEqual(calls[before:], ["HasseEdgeExact", "CompleteAudit"])
            self.assertEqual(len(calls), len(self.full.files)+len(self.stages)+1)
            calls.clear()
            self.assertEqual(queue.queue(work, self.stages, state, {}, None, resume=True), chain)
            self.assertFalse(calls)


if __name__ == "__main__":
    main()
