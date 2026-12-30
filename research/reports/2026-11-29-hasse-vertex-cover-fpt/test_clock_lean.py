"""Python-only checks of the clock audit generator and log parser."""
from contextlib import redirect_stdout
from io import StringIO
import re
from unittest import TestCase, main
from unittest.mock import patch

import check_clock_lean as clock


class ClockTests(TestCase):
    @classmethod
    def setUpClass(cls):
        with redirect_stdout(StringIO()):
            cls.plan = clock.DRIVER["plan"]()
        with patch.dict(clock.DRIVER, plan=lambda: cls.plan):
            cls.small = clock.scope(["HasseDifferences"])

    def test_imports_and_catalogue(self):
        roots = ["HasseEdgeExact", "HasseDispatchPaired"]
        with patch.dict(clock.DRIVER, plan=lambda: self.plan):
            audit = clock.scope(roots)
        paths, graph, requests = self.plan
        owners = clock.DRIVER["dependency_closure"](graph, roots)
        self.assertEqual(audit.files, [p for p in paths if p.stem in owners])
        self.assertEqual(re.findall(r"^import (\w+)", audit.source, re.M), roots)
        self.assertEqual(set(re.findall(r"`(\w+)", clock.DRIVER["audit_sections"](audit.source)[1])),
                         owners)
        self.assertEqual(re.findall(r"^#print axioms (\S+)", audit.source, re.M), audit.names)
        samples = {n for path in audit.files for n in clock.DRIVER["sweep_theorems"](
            clock.DRIVER["source"](path))}
        self.assertTrue(samples <= set(audit.names) <= set(requests))
        for suffix in ("Differences.change_one", "Minor.Tails.slices_eq", "Minor.Tails.span63",
                       "Minor.Tails.positive_bits", "edge_remainder_iff", "edge_tail_exact",
                       "SampleSweep.EmptyPaired.execution"):
            self.assertIn("HasseCounting.Stack."+suffix, audit.names)

    def test_small_root(self):
        audit = self.small
        self.assertEqual([p.stem for p in audit.files], ["HasseDifferences"])
        self.assertEqual(len(audit.names), 5)
        self.assertTrue(all(n.startswith("HasseCounting.Stack.Differences.") for n in audit.names))
        self.assertIn("theorems ≥ 5 ", audit.source)
        self.assertIn("Lean.collectAxioms", audit.source)

    def test_missing_and_duplicate_inputs(self):
        with patch.dict(clock.DRIVER, plan=lambda: self.plan):
            for roots in ([], ["HasseDifferences", "Missing"], ["HasseDifferences"]*2):
                with self.assertRaises(ValueError):
                    clock.scope(roots)
        for files, requests in ((self.small.files, ["Missing"]),
                                (self.small.files*2, self.small.names)):
            with self.assertRaises(ValueError):
                clock.targets(files, requests, {"HasseDifferences"})

    def test_synthetic_log(self):
        audit = self.small
        lines = ["1 modules, 8 stored entries, 8 declarations, 5 theorem entries",
                 "Replay scope 8 eligible, 0 recursive companions", "Axiom union [propext]",
                 *(f"'{name}' depends on axioms: [propext]" for name in audit.names), audit.marker]
        log = "\n".join(lines)+"\n"
        with redirect_stdout(StringIO()):
            audit.check(log)
            for i in range(len(lines)):
                with self.assertRaises(ValueError):
                    audit.check("\n".join(lines[:i]+lines[i+1:]))
            for bad in (log.replace("5 theorem", "4 theorem"), log.replace("propext", "bogus"),
                        log.replace(audit.marker, audit.marker+"0"), lines[3]+"\n"+log,
                        "warning: failed\n"+log, "error: failed\n"+log, log+audit.marker):
                with self.assertRaises(ValueError):
                    audit.check(bad)


if __name__ == "__main__":
    main()
