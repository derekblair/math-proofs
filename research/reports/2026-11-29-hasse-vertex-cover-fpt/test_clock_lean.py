"""Python-only checks of the clock audit generator and log parser."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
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

    def test_stages(self):
        paths, graph, requests = self.plan
        with patch.dict(clock.DRIVER, plan=lambda: self.plan):
            early = clock.scope([], stage="independent")
            full = clock.scope([], stage="complete")
            with self.assertRaises(ValueError):
                clock.scope(["HasseDifferences"], stage="complete")
        self.assertEqual(full.files, paths)
        self.assertEqual(full.names, requests)
        original = clock.DRIVER["AUDIT"].read_text()
        tail = original[original.index("\n#print axioms ")+1:]
        self.assertTrue(full.source.endswith(tail+f'#eval IO.println "{full.marker}"\n'))
        self.assertEqual(len(re.findall(r"^example\b", full.source, re.M)), 41)
        self.assertEqual(len(re.findall(r"^example\b", early.source, re.M)), 33)
        self.assertIn(":= edge_grids_exact", full.source)
        self.assertNotIn("edge_grids_exact", early.source)
        self.assertIn(":= edge_power_replays", early.source)
        self.assertIn("CoMoMActualLoop.activeRun_exact", early.names)
        self.assertIn("HasseCounting.Stack.Pivot.lower", early.names)
        for bad in (original.replace("-- Begin exact count checks", ""),
                    original.replace("-- End exact count checks", "")):
            with self.assertRaises(ValueError):
                clock.audit_tail(bad, early.names, "independent")
        self.assertEqual(early.files, paths[:len(early.files)])
        self.assertLess(set(early.names), set(full.names))
        prefix = {p.stem for p in early.files}
        self.assertIn("HasseEdgeRange252", prefix)
        self.assertNotIn("HasseEdgeExact", prefix)
        for name in graph:
            deps = clock.DRIVER["dependency_closure"](graph, [name])
            self.assertEqual(name in prefix, not any(d.startswith("HasseEdgeProof") for d in deps))

    def test_named_coverage(self):
        check = clock.DRIVER["check_inventory"]
        inventory = {"A": [("X.proof", True), ("X.next", True)], "B": [("Y.data", False)]}
        requests = ["X.proof", "X.next", "Y.data"]
        self.assertEqual(check(inventory, requests), set(requests[:2]))
        for bad in [requests[1:], requests[:2], requests*2, requests+["Y.other"]]:
            with self.assertRaises(ValueError):
                check(inventory, bad)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            check(dict(inventory, C=inventory["B"]), requests)

    def test_inventory_guard(self):
        check = clock.DRIVER["audit_guard"]
        guard = "theorems ≥ 33"
        self.assertEqual(check(guard, 33), guard)
        for bad in ("", guard*2, "theorems ≥ 3", "theorems ≥ 330"):
            with self.assertRaisesRegex(ValueError, "audit guard"):
                check(bad, 33)

    def test_public_syntax(self):
        code = """namespace X.Y
private theorem localProof : True := trivial
@[simp] protected lemma ok : True := trivial
namespace Z
def one := 1
end Z
end X.Y"""
        self.assertEqual(list(clock.declarations(code)), [("X.Y.ok", True), ("X.Y.Z.one", False)])
        for bad in ("namespace X", "theorem strange$ : True", "public lemma unsupported"):
            with self.assertRaises(ValueError):
                list(clock.declarations(bad))

    def test_stage_order(self):
        graph = {"Leaf": [], "Root": ["Leaf"], "Solo": [], "HasseEdgeProof00": ["Root"],
                 "Total": ["HasseEdgeProof00"]}
        paths = list(map(Path, graph))
        roots = clock.stage_roots
        self.assertEqual(roots(paths, graph, "independent"), ["Root", "Solo"])
        self.assertEqual(roots(paths, graph, "complete"), ["Solo", "Total"])
        for bad in (paths[:-1], paths*2, paths[::-1], paths[:2]+paths[3:]+paths[2:3]):
            with self.assertRaises(ValueError):
                roots(bad, graph, "independent")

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

    def test_private_proofs_and_owners(self):
        code = "namespace X\nprivate lemma local : True := trivial\nend X"
        self.assertEqual(list(clock.declarations(code, private=True)), [("X.local", True)])
        for bad in ("private lemma x$ : True := trivial", "private theorem «name» : True := trivial"):
            with self.assertRaises(ValueError):
                list(clock.declarations(bad, private=True))
        owners = clock.DRIVER["source_owners"](self.plan[0])
        self.assertEqual(len(owners), 8843)
        private = [proof for name, (_, proof) in owners.items() if name.startswith("_private.")]
        self.assertEqual((sum(private), len(private)-sum(private)), (1093, 301))
        self.assertEqual(owners["HasseCounting.Stack.SampleSweep.Segment.replayBase"],
                         ("HasseEdgeReplay", False))
        for name, proof in (("power_replay", True), ("replay_of_fixed", True)):
            owner, = (entry for n, entry in owners.items()
                      if n.startswith("_private.HasseEdgeReplay.") and n.endswith("."+name))
            self.assertEqual(owner, ("HasseEdgeReplay", proof))
        self.assertTrue(any(n.endswith(".left?") for n in owners))
        expected = {"A.x": ("A", True), "B.f": ("B", False), "_private.A.0.A.h": ("A", True)}
        rows = ["Owned A true [propext] A.x", "Owned B false [] B.f",
                "Owned A true [Quot.sound] _private.A.0.A.h", "Owned B false [] generated",
                "2 modules, 5 stored entries, 4 declarations, 2 theorem entries",
                "Replay scope 4 eligible, 0 recursive companions", "Axiom union [propext, Quot.sound]",
                "'A.x' depends on axioms: [propext]"]
        log = "\n".join(rows)
        check = clock.DRIVER["check_audit"]

        def verify(text, previous=None):
            check(text, ["A.x"], {"A", "B"}, files=[Path("A.lean"), Path("B.lean")], previous=previous)

        with patch.dict(check.__globals__, source_owners=lambda _: expected), redirect_stdout(StringIO()):
            history = {}
            verify(log, history)
            verify(log.replace("B false [] generated", "A false [] generated"), history)
            for old, new in [("A true [Quot.sound]", "B true [Quot.sound]"),
                             ("_private.A.0.A.h", "A.h"), ("[] generated", "[] B.f"),
                             ("[propext] A.x", "[] A.x"), ("[Quot.sound]", "[bad]"),
                             ("B false [] B.f", "B true [] B.f"), ("Owned B", "Owned C"),
                             ("Axiom union [propext,", "Axiom union [propext, Classical.choice,"),
                             ("Owned B false", "Owned B incomplete")]:
                with self.subTest(old=old), self.assertRaises(ValueError):
                    verify(log.replace(old, new))
            with self.assertRaisesRegex(ValueError, "changed source"):
                verify(log.replace("[] B.f", "[propext] B.f"), history)

    def test_recursive_companion_and_original(self):
        check = clock.DRIVER["check_audit"]
        files = [Path("A.lean"), Path("B.lean")]
        log = ("Owned A true [propext] x\nOwned B false [] f\n"
               "Owned B false [] f._unsafe_rec\nReplay companion B f._unsafe_rec\n"
               "2 modules, 3 stored entries, 3 declarations, 1 theorem entries\n"
               "Replay scope 2 eligible, 1 recursive companions\nAxiom union [propext]\n"
               "'x' depends on axioms: [propext]\n")

        def verify(text):
            return check(text, ["x"], {"A", "B"}, files=files)

        with patch.dict(check.__globals__, source_owners=lambda _: {"x": ("A", True)}), \
                redirect_stdout(StringIO()):
            self.assertEqual(verify(log), {("B", "f._unsafe_rec")})
            for bad in (log.replace("companion B f", "companion  B fake"),
                        log.replace("companion B f", "companion B  f"),
                        log.replace("companion B", "companion A"),
                        log.replace("[] f\n", "[] g\n"),
                        log.replace("B false [] f\n", "A false [] f\n"),
                        log.replace("B false [] f\n", "B true [] f\n").replace("1 theorem", "2 theorem"),
                        log.replace("[] f._unsafe_rec", "[] g._unsafe_rec"),
                        log+"Replay companion B f._unsafe_rec\n"):
                with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "recursive"):
                    verify(bad)

    def test_synthetic_log(self):
        audit = self.small
        lines = ["1 modules, 8 stored entries, 8 declarations, 5 theorem entries",
                 *(f"Owned HasseDifferences true [propext] {name}" for name in audit.names),
                 "Owned HasseDifferences false [] HasseCounting.Stack.Differences.difference",
                 "Owned HasseDifferences false [] aux1", "Owned HasseDifferences false [] aux2",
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
                        "Audit.lean:93:9: error(lean.unknownIdentifier): bad proof\n"+log,
                        "Audit.lean:9:3-10:4: warning(lean.deprecated): bad name\n"+log,
                        "warning: failed\n"+log, "error: failed\n"+log, log+audit.marker):
                with self.assertRaises(ValueError):
                    audit.check(bad)


if __name__ == "__main__":
    main()
