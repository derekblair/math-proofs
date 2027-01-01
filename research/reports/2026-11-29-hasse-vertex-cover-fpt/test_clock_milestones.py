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
from check_clock_lean import (DRIVER, audit_tail, count_stages, grid_check, prefix_stages,
                              residual_check, sparse_scope)


class MilestoneTests(TestCase):
    @classmethod
    def setUpClass(cls):
        with redirect_stderr(StringIO()):
            cls.stages = queue.audit_stages(True)
            cls.prioritized = queue.audit_stages(True, [265], counts_first=True)
        with redirect_stdout(StringIO()):
            cls.plan = DRIVER["plan"]()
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

    def test_residual_sum(self):
        # Groups arrive by file size. Join their proofs in batch order.
        source = "\n".join(residual_check([63, 62, 31], 115750838210))
        self.assertIn("Span 0 124 x0 ∧", source)
        self.assertIn("Span 128 120 x128 ∧", source)
        self.assertIn("totalJobs Job.count = 115750838210 + (x0 + x128)", source)
        join = source.split("have h := ")[1]
        self.assertEqual(re.findall(r"(?:span|h)\d+", join),
                         ["h0", "span31", "h128", "span62", "span63"])
        self.assertIn("Span 4 252 x4 ∧", "\n".join(residual_check([0], 0)))
        self.assertIn("Span.complete", dict(self.stages)["CountAudit64"].source)
        self.assertNotIn("have gap (b n", dict(self.stages)["CountAudit64"].source)
        for bad in ([-1], [64], [0, 0]):
            with self.assertRaises(ValueError):
                residual_check(bad, 0)

    def test_sparse_costs(self):
        with redirect_stderr(StringIO()):
            audit = sparse_scope([63, 31, 62])
        self.assertIn("115750838210 proposed bits, 229836961322 proposed inspections", audit.subtotal)
        self.assertIn("Sparse.charge 124 + Sparse.charge 248 + Sparse.charge 252 = 229836961322",
                      audit.source)
        self.assertIn("Span 128 120 x128 ∧", audit.source)
        self.assertIn("Sparse.charge_eq 0 span31", audit.source)
        self.assertIn("Sparse.charge_eq 5 span62", audit.source)
        self.assertIn("Sparse.charge_eq 6 span63", audit.source)
        self.assertIn("Layout.gridInspections 2 (k.val+3)", audit.source)
        self.assertIn(r"Finset.range 64 \ ({31, 62, 63} : Finset ℕ)", audit.source)
        self.assertIn("Sparse.portion_eq k.val k.isLt 5 (r := 62)", audit.source)
        self.assertIn("← Finset.sum_sdiff incl", audit.source)
        self.assertIn("[282483455509612, 3258275, 2130672, 800094047280]", audit.source)
        self.assertIn("Nat.ModEq.add_right_cancel' b", audit.source)
        modules = {p.stem for p in audit.files}
        self.assertTrue({"HasseEdgeSparseRows", "HasseEdgeVisitData", "HasseEdgeTailData"} <= modules)
        self.assertTrue({"HasseEdgeVisitChecks", "HasseEdgeTailChecks", "HasseEdgeProof47",
                         "HasseEdgePositiveTotal"}.isdisjoint(modules))
        for bad in ([], [31, 31], [30], [64]):
            with self.assertRaises(ValueError):
                sparse_scope(bad)

    def test_first_weight_four_group(self):
        # Numeric order differs from the order in Sparse.first.
        with redirect_stderr(StringIO()):
            audit = sparse_scope([63, 15, 31])
        self.assertIn("example : Span 60 4 237597514929 := span15", audit.source)
        self.assertIn("Sparse.charge_eq 7 span15", audit.source)
        self.assertIn("Sparse.portion_eq k.val k.isLt 7 (r := 15)", audit.source)
        self.assertIn("jobs 62, slices 992", audit.subtotal)
        for gap in ("0 60", "64 60", "128 124"):
            self.assertIn(f"Span {gap} x", audit.source)
        self.assertIn("814445105188 proposed inspections", audit.subtotal)

    def test_residual_moduli(self):
        # With zero visit columns the common cost is the entire known part.
        # Check the zero case and both 22-bit reductions.
        source = "\n".join(grid_check([31], 282483455509612, [[0]*10 for _ in range(128)]))
        self.assertIn("2^(([49, 22, 22, 40] : List ℕ).getD k.val 0)", source)
        self.assertIn(str([0, (3258275-282483455509612) % 2**22,
                           (2130672-282483455509612) % 2**22,
                           (800094047280-282483455509612) % 2**40]), source)
        self.assertNotIn("sum_insert", source)

    def test_bad_prefix(self):
        for n in (0, -1, 65, "all"):
            with self.assertRaises(ValueError):
                list(count_stages(self.early, self.full, [n]))
        with self.assertRaisesRegex(ValueError, "unexpected certificate queue"):
            list(count_stages(self.full, self.early, [1]))

    def test_counts_first(self):
        _, graph, _ = self.plan
        stages = dict(self.prioritized)
        self.assertEqual([len(a.files) for _, a in self.prioritized],
                         [265, 363, 364, 365, 367, 371, 379, 395, 427, 428, 497, 902])
        previous, names = [], set()
        for key, audit in self.prioritized:
            self.assertEqual(audit.files[:len(previous)], previous)
            self.assertLess(names, set(audit.names))
            imports = DRIVER["imports"](DRIVER["cleaned"](Path(key+".lean"), audit.source))
            owners = {p.stem for p in audit.files}
            self.assertEqual(DRIVER["dependency_closure"](graph, imports), owners)
            self.assertEqual(len(owners), len(audit.files))
            self.assertEqual(re.findall(r"^#print axioms (\S+)", audit.source, re.M), audit.names)
            entries = DRIVER["source_owners"](audit.files)
            public = {n for n, (_, proof) in entries.items() if proof and not n.startswith("_private.")}
            self.assertLessEqual(public, set(audit.names))
            self.assertEqual(audit.minimum, len(public))
            if key.startswith("CountAudit"):
                original = dict(self.stages)[key]
                self.assertEqual(audit.subtotal, original.subtotal)
                self.assertEqual(audit.source.split("namespace HasseCounting.Stack.Minor.Tails\n")[-1]
                                 .split("#eval")[0],
                                 original.source.split("namespace HasseCounting.Stack.Minor.Tails\n")[-1]
                                 .split("#eval")[0])
            previous, names = audit.files, set(audit.names)

        positive = DRIVER["dependency_closure"](graph, ["HasseEdgePositiveTotal"])
        exact = DRIVER["dependency_closure"](graph, ["HasseEdgeExact"])
        reductions = {"HasseEdgeVisitChecks", "HasseEdgeTailChecks"}
        self.assertTrue(reductions.isdisjoint(positive))
        self.assertLessEqual(reductions, exact)
        self.assertEqual(positive, {p.stem for p in stages["CountAuditpositive"].files})
        self.assertEqual(exact, {p.stem for p in stages["ExactAudit"].files})
        checks = self.full.source.split("-- Begin exact count checks\n")[1].split("-- End exact count checks")[0]
        self.assertIn(checks, stages["ExactAudit"].source)
        full = stages["CompleteAudit"]
        self.assertEqual(set(full.files), set(self.full.files))
        self.assertEqual(full.source.rsplit("#eval", 1)[0], self.full.source.rsplit("#eval", 1)[0])
        self.assertNotEqual(full.marker, self.full.marker)
        done = set()
        for path in full.files:
            self.assertTrue(done.issuperset(graph[path.stem]))
            done.add(path.stem)

    def test_counts_first_without_group_milestones(self):
        with redirect_stderr(StringIO()):
            stages = queue.audit_stages(False, counts_first=True)
        self.assertEqual(stages, [self.prioritized[1], *self.prioritized[-3:]])
        with self.assertRaisesRegex(ValueError, "increase strictly"):
            list(prefix_stages(stages[0][1], [363]))

    def test_deferred_order(self):
        paths, graph, _ = self.plan
        with redirect_stderr(StringIO()):
            stages = queue.audit_stages(True, [265, 594], defer_batches=True)
        self.assertEqual([k for k, _ in stages[:3]],
                         ["PrefixAudit265", "PrefixAudit594", "BeforeBatchesAudit"])
        self.assertEqual([a.files for _, a in stages[:2]], [paths[:265], paths[:594]])
        before = stages[2][1]
        checks = {"HasseEdgeVisitChecks", "HasseEdgeTailChecks"}
        ready = [p for p in self.early.files if checks.isdisjoint(DRIVER["dependency_closure"](graph, [p.stem]))]
        self.assertEqual(before.files, ready)
        self.assertEqual((len(ready), len(before.names), before.minimum), (824, 4576, 4212))
        self.assertIn("HasseEdgeCertificates", {p.stem for p in ready})
        self.assertEqual(len(re.findall(r"^example\b", before.source, re.M)), 8)
        for name in ("edge_pass", "edge_nodes", "edge_det_negative", "edge_system_signs",
                     "det_formula", "edge_first"):
            self.assertRegex(before.source, rf"(?m)^ *[^#\n]*\b{name}\b")
        self.assertNotIn("edge_unsigned_4", before.source)
        self.assertIn(":= edge_power_replays", before.source)
        replay = DRIVER["dependency_closure"](graph, ["HasseEdgeReplay"])
        self.assertTrue(checks.isdisjoint(replay))
        self.assertTrue(replay.issubset({p.stem for p in ready}))
        self.assertNotIn("HasseEdgePredictions", replay)
        self.assertIn("HasseEdgeThree", replay)
        windows = DRIVER["dependency_closure"](graph, ["HasseEdgeWindows"])
        self.assertEqual(windows - replay, {"HasseEdgeWindows", "HasseEdgeDrainBounds"})
        self.assertTrue(checks.isdisjoint(windows))
        readings = DRIVER["dependency_closure"](graph, ["HasseEdgeReadings"])
        self.assertEqual(readings, windows | {"HasseEdgeReadings"})
        for proof in ("edge_inspection_limit", "edge_high_digits", "edge_readings_iff", "edge_clock_test",
                      "edge_split_clock_test"):
            self.assertIn("HasseCounting.Stack.SampleSweep.Segment."+proof, before.names)
        self.assertIn(":= edge_grid_windows", before.source)
        self.assertIn("HasseCounting.Stack.SampleSweep.Segment.edge_budgets_of_windows", before.names)
        ready_set = set(ready)
        key, visits = stages[3]
        self.assertEqual(key, "BeforeTailsAudit")
        later = [p for p in self.early.files if "HasseEdgeTailChecks" in
                 DRIVER["dependency_closure"](graph, [p.stem])]
        self.assertEqual(visits.files, ready + [p for p in self.early.files if p not in ready_set and p not in later])
        self.assertEqual((len(visits.files), len(visits.names), visits.minimum), (831, 4627, 4263))
        self.assertEqual(len(re.findall(r"^example\b", visits.source, re.M)), 29)
        self.assertIn(":= edge_residues_49", visits.source)
        self.assertIn(":= edge_tail_by_order", visits.source)
        self.assertIn(":= edge_residues_48", visits.source)
        self.assertIn(":= edge_first_window", visits.source)
        self.assertNotIn(":= edge_grid_residues", visits.source)
        self.assertIn(":= edge_grid_residues", self.full.source)
        self.assertNotIn("edge_residues_46", visits.source)
        self.assertIn(":= edge_residues_46", self.full.source)
        self.assertIn(":= edge_power_replays", visits.source)
        self.assertIn("edge_absolute_predictions rest", visits.source)
        balance = DRIVER["dependency_closure"](graph, ["HasseEdgeBalance"])
        self.assertNotIn("HasseEdgePositiveTotal", balance)
        self.assertFalse(any(name.startswith("HasseEdgeProof") for name in balance))
        self.assertIn("Minor.Tails.Balance.count_split", self.early.source)
        self.assertIn("edge_residual_iff", self.early.source)
        self.assertNotIn("edge_residual_iff", visits.source)
        self.assertIn(":= edge_residues_45", self.early.source)
        self.assertNotIn("edge_residues_45", visits.source)
        self.assertNotIn("edge_tail_tight", visits.source)
        self.assertNotIn("edge_grids_exact", visits.source)
        self.assertEqual(stages[-1][1].files, visits.files + later + paths[len(self.early.files):])
        for (key, audit), (old_key, old) in zip(stages[4:], self.stages, strict=True):
            self.assertEqual(key, old_key)
            self.assertEqual(set(audit.files), set(old.files))
            self.assertEqual(audit.source.rsplit("#eval", 1)[0], old.source.rsplit("#eval", 1)[0])
            self.assertNotEqual(audit.marker, old.marker)
        for key, audit in stages:
            roots = DRIVER["imports"](DRIVER["cleaned"](Path(key+".lean"), audit.source))
            self.assertEqual(DRIVER["dependency_closure"](graph, roots), {p.stem for p in audit.files})

    def test_grid_last(self):
        _, graph, _ = self.plan
        with redirect_stderr(StringIO()):
            stages = queue.audit_stages(True, [265, 594], grid_last=True)
        self.assertEqual([len(a.files) for _, a in stages],
                         [265, 594, 824, 825, 826, 828, 832, 840, 856, 888, 889, 896, 902])
        previous = []
        for key, audit in stages:
            self.assertEqual(audit.files[:len(previous)], previous)
            roots = DRIVER["imports"](DRIVER["cleaned"](Path(key+".lean"), audit.source))
            self.assertEqual(DRIVER["dependency_closure"](graph, roots), {p.stem for p in audit.files})
            self.assertEqual(re.findall(r"^#print axioms (\S+)", audit.source, re.M), audit.names)
            if key.startswith("CountAudit"):
                self.assertEqual(audit.subtotal, dict(self.stages)[key].subtotal)
            previous = audit.files
        positive, visits, complete = [audit for _, audit in stages[-3:]]
        self.assertEqual(len(re.findall(r"^example\b", positive.source, re.M)), 73)
        self.assertIn("totalJobs Job.count = 37278589560845 := positive_bits", positive.source)
        self.assertNotIn("edge_tail_split", positive.source)
        self.assertEqual(len(re.findall(r"^example\b", visits.source, re.M)), 29)
        self.assertIn(":= edge_residues_49", visits.source)
        self.assertIn(":= edge_tail_by_order", visits.source)
        self.assertIn(":= edge_residues_48", visits.source)
        self.assertIn(":= edge_first_window", visits.source)
        self.assertNotIn(":= edge_grid_residues", visits.source)
        self.assertIn(":= edge_grid_residues", self.full.source)
        self.assertNotIn("edge_residues_46", visits.source)
        self.assertIn(":= edge_residues_46", self.full.source)
        self.assertIn("edge_absolute_predictions rest", visits.source)
        self.assertNotIn("edge_tail_exact", visits.source)
        self.assertEqual(set(complete.files), set(self.full.files))
        self.assertEqual(complete.source.rsplit("#eval", 1)[0], self.full.source.rsplit("#eval", 1)[0])

    def test_positive_sum_without_grid_reductions(self):
        """The independent modules can be joined with all 64 groups before either grid."""
        paths, graph, _ = self.plan
        with redirect_stderr(StringIO()):
            stages = queue.audit_stages(False, grid_last=True)
        self.assertEqual([k for k, _ in stages],
                         ["BeforeBatchesAudit", "CountAuditpositive", "BeforeTailsAudit", "CompleteAudit"])
        tail = "HasseEdgeTailChecks"
        for (_, audit), avoid, expected in ((stages[1], {tail, "HasseEdgeVisitChecks"}, (889, 4641, 4277)),
                                           (stages[2], {tail}, (896, 4692, 4328))):
            files = [p for p in paths if avoid.isdisjoint(DRIVER["dependency_closure"](graph, [p.stem]))]
            self.assertEqual(set(files), set(audit.files))
            self.assertEqual((len(files), len(audit.names), audit.minimum), expected)
            self.assertIn("HasseCounting.Stack.Minor.Tails.positive_bits", audit.names)
            self.assertNotIn("HasseCounting.Stack.Minor.Tails.split_remainder", audit.names)
            self.assertNotIn("HasseCounting.Stack.edge_tail_exact", audit.names)

    def test_deferred_guards(self):
        paths, graph, requests = self.plan
        with self.assertRaisesRegex(ValueError, "one audit order"):
            queue.audit_stages(False, counts_first=True, defer_batches=True)
        for other in ("counts_first", "defer_batches"):
            with self.assertRaisesRegex(ValueError, "one audit order"):
                queue.audit_stages(False, grid_last=True, **{other: True})
        missing = {k: v for k, v in graph.items() if k != "HasseEdgeTailChecks"}
        with patch.dict(DRIVER, plan=lambda: (paths, missing, requests)):
            with self.assertRaisesRegex(ValueError, "missing grid batch checks"):
                queue.deferred_scopes()
        with patch.dict(DRIVER, plan=lambda: (paths[::-1], graph, requests)):
            with self.assertRaisesRegex(ValueError, "invalid build order"):
                queue.deferred_scopes()
        with redirect_stderr(StringIO()), self.assertRaisesRegex(ValueError, "before module 824"):
            queue.audit_stages(False, [824], defer_batches=True)
        text = DRIVER["AUDIT"].read_text()
        for block, stage in (("tail", "before-tails"), ("pre-grid", "before-batches"), ("exact count", "exact")):
            for marker in (f"-- Begin {block} checks", f"-- End {block} checks"):
                for replacement in ("", marker+"\n"+marker):
                    with self.assertRaisesRegex(ValueError, f"invalid {block} check markers"):
                        audit_tail(text.replace(marker, replacement), [], stage)

    def test_grid_last_restart(self):
        with redirect_stderr(StringIO()):
            stages = queue.audit_stages(False, grid_last=True)
        _, positive, visits, full = stages
        first = [p.stem for p in visits[1].files[len(positive[1].files):]]
        second = [p.stem for p in full[1].files[len(visits[1].files):]]
        self.assertEqual([first[0], second[0]], ["HasseEdgeVisitChecks", "HasseEdgeTailChecks"])
        self.check_restart(stages, [*first, visits[0], *second, full[0]], stop=first[0], completed=positive[0])
        self.check_restart(stages, [*second, full[0]], stop=second[0], completed=visits[0])

    def test_deferred_restart(self):
        with redirect_stderr(StringIO()):
            stages = queue.audit_stages(False, defer_batches=True)
        before, visits, early, full = stages
        first = [p.stem for p in visits[1].files[len(before[1].files):]]
        second = [p.stem for p in early[1].files[len(visits[1].files):]]
        self.assertEqual([first[0], second[0]], ["HasseEdgeVisitChecks", "HasseEdgeTailChecks"])
        rest = [*second, early[0], *(p.stem for p in full[1].files[len(early[1].files):]), full[0]]
        self.check_restart(stages, [*first, visits[0], *rest], stop=first[0], completed=before[0])
        self.check_restart(stages, rest, stop=second[0], completed=visits[0])

    def test_bad_count_imports(self):
        paths, graph, requests = self.plan
        for name, deps, message in (("HasseEdgePositiveTotal", [], "positive sum imports"),
                                    ("HasseEdgeExact", [], "exact clock imports"),
                                    ("HasseEdgeCertificates", ["HasseEdgeProof63"], "invalid build order")):
            with patch.dict(DRIVER, plan=lambda: (paths, {**graph, name: deps}, requests)):
                with self.assertRaisesRegex(ValueError, message):
                    queue.counts_first_scopes()

    def test_early_prefixes(self):
        for counts in ([0], [836], [265,265], [618,265], [True], [837]):
            with self.assertRaisesRegex(ValueError, "increase strictly"):
                list(prefix_stages(self.early, counts))
        with redirect_stderr(StringIO()):
            stages = queue.audit_stages(False, [265, 621, 724])
        self.assertEqual([name for name, _ in stages],
                         ["PrefixAudit265", "PrefixAudit621", "PrefixAudit724",
                          "IndependentAudit", "CompleteAudit"])
        _, graph, _ = self.plan
        previous = set()
        for (_, audit), n, requests in zip(stages[:3], (265,621,724), (2682,4006,4317), strict=True):
            self.assertEqual(audit.files, self.early.files[:n])
            roots = re.findall(r"^import (\w+)$", audit.source, re.M)
            self.assertEqual(DRIVER["dependency_closure"](graph, roots), {p.stem for p in audit.files})
            self.assertEqual(len(audit.names), requests)
            self.assertLess(previous, set(audit.names))
            self.assertEqual(re.findall(r"^#print axioms (\S+)", audit.source, re.M), audit.names)
            self.assertNotIn("example :", audit.source)
            self.assertIn(f"theorems ≥ {audit.minimum}", audit.source)
            previous = set(audit.names)
        with patch.dict(DRIVER, imports=lambda _: ["Future"]):
            with self.assertRaisesRegex(ValueError, "invalid prefix"):
                list(prefix_stages(self.early, [265]))

    def test_full_restart(self):
        # Text placeholders exercise every receipt, never the actual compiler.
        stages = [(f"PrefixAudit{len(a.files)}", a) for a in prefix_stages(self.early, [265,621,724])]
        self.check_restart(stages+self.stages, ["HasseEdgeExact", "CompleteAudit"])

    def test_counts_first_restart(self):
        audits = dict(self.prioritized)
        rest = audits["CompleteAudit"].files[len(audits["ExactAudit"].files):]
        self.check_restart(self.prioritized, ["HasseEdgeExact", "ExactAudit",
                                             *(p.stem for p in rest), "CompleteAudit"])

    def check_restart(self, stages, expected, *, stop="HasseEdgeExact", completed="CountAuditpositive"):
        names = dict(stages)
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
                if name == stop and calls.count(name) == 1:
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
                queue.queue(work, stages, state, {}, None)
            self.assertTrue((work / "done" / completed / "receipt.json").is_file())
            self.assertFalse((work / "done" / stop).exists())
            before = len(calls)
            chain = queue.queue(work, stages, state, {}, None, resume=True)
            self.assertEqual(calls[before:], expected)
            self.assertEqual(len(calls), len(self.full.files)+len(stages)+1)
            calls.clear()
            self.assertEqual(queue.queue(work, stages, state, {}, None, resume=True), chain)
            self.assertFalse(calls)


if __name__ == "__main__":
    main()
