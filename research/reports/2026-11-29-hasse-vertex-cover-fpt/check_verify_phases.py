"""Exercise the verification driver with mocks and small Python subprocesses."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import re
from shutil import which
import subprocess
import sys
from runpy import run_path
from tempfile import TemporaryDirectory
from unittest import TestCase, main, skipUnless
from unittest.mock import patch


driver = run_path(str(Path(__file__).with_name("check-machine.py")))
build = driver["build"]


class PhaseTests(TestCase):
    def simulate(self, failures=(), *, invalid=(), drift=None, bad_pin=False, replay=None,
                 axiom="propext", checks="import M1", extra_imports=None, fatal=None,
                 full=False, solo="import M0", headline_audit=None, size=17, second_root="M1",
                 change=None):

        order = [Path(f"M{i}.lean") for i in range(size)]
        graph = {file.stem: [] for file in order}
        graph["M1"] = ["M0"]
        graph.update(extra_imports or {})
        calls = []

        def inputs():
            return {"HEAD": "new" if drift == "HEAD" and calls else "old",
                    "sources": {"M0.lean": "new" if drift == "M0.lean" and calls else "old"}}

        def packages(_, search):
            self.assertEqual(search, "/fixture")
            head = "new" if bad_pin or (drift == "mathlib" and calls) else "old"
            return {"mathlib": {"HEAD": head, "pin": "old", "tracked_changes": False}}

        def lake(args, **kwargs):
            self.assertEqual(args, ["lake", "env", "printenv", "LEAN_PATH"])
            self.assertNotIn("LEAN_PATH", kwargs["env"])
            return "/fixture\n"

        def process(args, **kwargs):
            self.assertEqual(kwargs["env"]["LEAN_PATH"], str(work) + os.pathsep + "/fixture")
            cmd = args[0]
            if cmd == "leanchecker":
                self.assertEqual(kwargs["env"]["LEAN_NUM_THREADS"], "1")
                cmd = "kernel-" + args[2]
            elif cmd == "lean" and args[-1] != "--version":
                self.assertEqual([x for x in args if str(x).startswith("-M")], ["-M49152"])
                cmd = args[-1].stem
            calls.append(cmd)
            if "-o" in args:
                args[args.index("-o")+1].write_text(f"fixture {cmd}")
            if change and change[0] == cmd:
                (work / change[1]).write_text("altered")
            proc = popen.return_value.__enter__.return_value
            proc.stdout = [f"fixture {cmd}\n"]
            if cmd == "HasseCoverHeadline":
                self.assertIn(f"--root={work / 'logs'}", args)
                code = args[-1].read_text()
                names = re.findall(r"^#print axioms (\S+)", code, re.M)
                proc.stdout.extend(f"'{name}' depends on axioms: [{axiom}]\n" for name in names)
                owners = re.findall(r"`(M\d+)\b", code)
                if headline_audit is None:
                    proc.stdout.extend([f"{len(owners)} modules, 8000 stored entries, "
                                        "7000 declarations, 5000 theorem entries\n",
                                        "Replay scope 6999 eligible, 1 recursive companions\n",
                                        "Replay companion M0 helper._unsafe_rec\n",
                                        "Axiom union [propext, Quot.sound]\n"])
                else:
                    proc.stdout.extend(headline_audit)
            if cmd == "HasseCoverAudit" and proc.stdout[0].strip() not in invalid:
                proc.stdout.extend([f"{size} modules, 9000 stored entries, "
                                    "8000 declarations, 6000 theorem entries\n",
                                    "Replay scope 7998 eligible, 2 recursive companions\n",
                                    "Replay companion M0 helper._unsafe_rec\n",
                                    f"Replay companion M{size-1} later._unsafe_rec\n",
                                    "Axiom union [propext, Quot.sound]\n"])
            if args[0] == "leanchecker":
                self.assertEqual(args[1], "-v")
                names = args[2:][::-1]
                if replay is not None and cmd == "kernel-M0":
                    names = replay
                proc.stdout.extend(f"replaying {name}\n" for name in names)
            proc.returncode = -9 if cmd == fatal else int(cmd in failures)
            return popen.return_value

        def validate(output, *_):
            if output.strip() in invalid:
                raise ValueError("invalid fixture")

        headlines = {"M0": {"first": "HasseCoverCountingFPT"}, second_root: {"second": "BooleanTime 4"}}
        # Use small text fixtures in place of compiled report objects.
        with TemporaryDirectory(prefix="hasse-check-") as tmp, \
                patch.dict(os.environ, LEAN_PATH="/ambient", HASSE_AFFINE_FULL="1" if full else "0"), \
                patch("subprocess.check_output", side_effect=lake), \
                patch("subprocess.Popen") as popen, \
                patch.dict(build.__globals__, check_replays=validate, check_solo=validate,
                           source_state=inputs, package_state=packages,
                           HEADLINES=headlines, scope_files=lambda _: order,
                           check_ownership=lambda *_: None,
                           source=lambda path: solo if path == driver["HALT"] else checks), \
                redirect_stdout(StringIO()):
            popen.side_effect = process
            work = Path(tmp) / "objects"
            if fatal:
                with self.assertRaises(subprocess.CalledProcessError) as error:
                    build(order, graph, [], work)
                self.assertEqual(error.exception.returncode, -9)
            elif (failures or invalid or drift or bad_pin or replay is not None or axiom != "propext"
                  or headline_audit is not None or change):
                with self.assertRaises(SystemExit):
                    build(order, graph, [], work)
            else:
                build(order, graph, [], work)
            logs = {path.stem: path.read_text() for path in (work / "logs").glob("*.log")}
            records = work / "logs/objects.sha256"
            self.manifest = records.read_text().splitlines() if records.exists() else []
            if "headline" in logs:
                self.headline_source = (work / "logs/HasseCoverHeadline.lean").read_text()
            before = json.loads((work / "logs/inputs-before.json").read_text())
            if not bad_pin:
                after = json.loads((work / "logs/inputs-after.json").read_text())
                self.assertEqual(driver["changed_inputs"](before, after), [drift] if drift else [])
        return calls, logs

    def test_success(self):
        calls, logs = self.simulate()
        self.assertEqual(set(logs), {"summary", "compile", "headline", "audit", "kernel", "execution"})
        self.assertEqual(calls[calls.index("M0"):],
                         ["M0", "M1", "HasseCoverHeadline", "kernel-M0", *[f"M{i}" for i in range(2, 17)],
                          "HasseCoverAudit", "kernel-M2", "HasseCoverChecks"])
        self.assertLess(logs["summary"].index("headline replay PASSED"),
                        logs["summary"].index("compile PASSED"))
        self.assertIn("headline PASSED", logs["summary"])
        self.assertIn("headline M1 eligible (2 modules)", logs["summary"])
        self.assertEqual(logs["kernel"].count("Matched kernel replay:"), 2)
        self.assertCountEqual(re.findall(r"^replaying (\S+)$", logs["kernel"], re.M),
                              [f"M{i}" for i in range(17)])
        self.assertIn("kernel replay passed.", logs["summary"])
        self.assertEqual(self.manifest, [
            sha256(f"fixture M{i}".encode()).hexdigest()+f"  M{i}.olean" for i in range(17)])

    def test_object_changes_invalidate_receipts(self):
        for when, path, marker in [
                ("HasseCoverHeadline", "M1.olean", "headline FAILED"),
                ("kernel-M0", "M0.olean", "headline replay FAILED"),
                ("M16", "M1.olean.server", "audit FAILED"),
                ("HasseCoverAudit", "M15.olean.private", "audit FAILED"),
                ("kernel-M2", "M2.olean", "kernel FAILED"),
                ("kernel-M2", "M0.olean", "kernel FAILED"),
                ("HasseCoverChecks", "M1.olean", "execution FAILED"),
                ("HasseCoverChecks", "M16.olean", "objects FAILED"),
                ("HasseCoverChecks", "logs/objects.sha256", "objects FAILED")]:
            with self.subTest(when=when, path=path):
                _, logs = self.simulate(change=(when, path), extra_imports={"M2": ["M0"]})
                self.assertIn(marker, logs["summary"])
                self.assertIn("objects FAILED", logs["summary"])
                self.assertNotIn("kernel replay passed.", logs["summary"])
                if when.startswith("kernel-"):
                    self.assertNotIn("Matched kernel replay: "+when[7:], logs["kernel"])

    def test_paired_execution_scope(self):
        for full, scope in [(True, "through halt"), (False, "through two terms only")]:
            calls, logs = self.simulate(full=full)
            self.assertEqual("solo" in logs, full)
            self.assertEqual("HasseCoverHalt" in calls, full)
            for prefix in ("Requested", "Matched"):
                self.assertIn(f"{prefix} paired execution {scope} (grouped, with individual windows).",
                              logs["summary"])

    def test_independent_grouped_halt(self):
        calls, logs = self.simulate(["M1"], full=True)
        self.assertIn("execution SKIPPED", logs["summary"])
        self.assertIn("solo PASSED", logs["summary"])
        self.assertEqual(calls[-1], "HasseCoverHalt")
        calls, logs = self.simulate(["M2"], full=True, solo="import M2")
        self.assertNotIn("HasseCoverHalt", calls)
        self.assertIn("solo SKIPPED (missing ['M2'])", logs["summary"])
        self.assertIn("execution PASSED", logs["summary"])
        for failure in (dict(failures=["HasseCoverHalt"]), dict(invalid=["fixture HasseCoverHalt"])):
            calls, logs = self.simulate(full=True, **failure)
            self.assertEqual(calls[-3:], ["kernel-M2", "HasseCoverHalt", "HasseCoverChecks"])
            self.assertIn("solo FAILED", logs["summary"])
            self.assertIn("execution PASSED", logs["summary"])
            self.assertNotIn("kernel replay passed.", logs["summary"])
        _, logs = self.simulate(full=True, failures=["HasseCoverChecks"])
        self.assertIn("solo PASSED", logs["summary"])
        self.assertIn("execution FAILED", logs["summary"])

    def test_unrelated_failure_preserves_headline_and_execution(self):
        calls, logs = self.simulate(["M16"])
        self.assertNotIn("HasseCoverAudit", calls)
        self.assertLess(calls.index("HasseCoverHeadline"), calls.index("M16"))
        self.assertEqual(calls[-2:], ["kernel-M2", "HasseCoverChecks"])
        for marker in ("compile FAILED", "headline PASSED", "audit SKIPPED",
                       "kernel PARTIAL", "execution PASSED"):
            self.assertIn(marker, logs["summary"])
        self.assertNotIn("kernel replay passed.", logs["summary"])

    def test_later_compiler_abort_preserves_only_the_checkpoint(self):
        calls, logs = self.simulate(fatal="M2")
        self.assertEqual([row.split()[1] for row in self.manifest], ["M0.olean", "M1.olean"])
        self.assertEqual(calls[-5:], ["M0", "M1", "HasseCoverHeadline", "kernel-M0", "M2"])
        self.assertEqual(set(logs), {"summary", "compile", "headline", "kernel"})
        self.assertIn("headline PASSED", logs["summary"])
        self.assertIn("headline replay PASSED", logs["summary"])
        self.assertIn("Matched kernel replay: M0 M1\n", logs["kernel"])
        self.assertNotIn("kernel PASSED", logs["summary"])
        self.assertIn("compile FAILED", logs["summary"])
        self.assertNotIn("kernel replay passed.", logs["summary"])

    def test_failure_blocks_dependents_across_the_checkpoint(self):
        calls, logs = self.simulate(["M1"], extra_imports={"M2": ["M1"], "M3": ["M2"]},
                                    checks="import M3")
        start = calls.index("M0")
        self.assertEqual(calls[start:start+5], ["M0", "M1", "HasseCoverHeadline", "kernel-M0", "M4"])
        self.assertIn("headline PARTIAL (checked ['M0'])", logs["summary"])
        self.assertIn("failed ['M1'], blocked ['M2', 'M3']", logs["summary"])
        self.assertIn("execution SKIPPED (missing ['M1', 'M2', 'M3'])", logs["summary"])
        self.assertIn("kernel PARTIAL (14 compiled modules replayed)", logs["summary"])
        self.assertNotIn("HasseCoverAudit", calls)
        self.assertNotIn("HasseCoverChecks", calls)

    def test_partial_headline_excludes_failed_roots(self):
        calls, logs = self.simulate(["M1"])
        self.assertIn("headline M1 SKIPPED", logs["summary"])
        self.assertIn("headline PARTIAL (checked ['M0'])", logs["summary"])
        self.assertEqual(driver["imports"](self.headline_source), ["M0"])
        self.assertEqual(re.findall(r"`(M\d+)\b", self.headline_source), ["M0"])
        self.assertEqual(re.findall(r"^#print axioms (\S+)", self.headline_source, re.M),
                         ["HasseCounting.Stack.SampleSweep.first"])
        self.assertIn("headline replay PARTIAL (checked ['M0'])", logs["summary"])
        self.assertIn("Matched kernel replay: M0\n", logs["kernel"])
        self.assertIn("execution SKIPPED", logs["summary"])
        self.assertNotIn("HasseCoverChecks", calls)

    def test_unused_prerequisite_of_failed_root_is_replayed_only_at_the_end(self):
        calls, logs = self.simulate(["M2"], second_root="M2", extra_imports={"M2": ["M1"]})
        self.assertEqual(re.findall(r"`(M\d+)\b", self.headline_source), ["M0"])
        self.assertLess(calls.index("kernel-M0"), calls.index("M3"))
        self.assertGreater(calls.index("kernel-M1"), calls.index("M16"))
        self.assertCountEqual(re.findall(r"^replaying (\S+)$", logs["kernel"], re.M),
                              [f"M{i}" for i in range(17) if i != 2])
        self.assertIn("kernel PARTIAL (16 compiled modules replayed)", logs["summary"])

    def test_execution_closure_changes_with_imports(self):
        calls, logs = self.simulate(["M0"], checks="import M2")
        self.assertIn("execution eligible (1 modules)", logs["summary"])
        self.assertIn("execution PASSED", logs["summary"])
        self.assertNotIn("HasseCoverHeadline", calls)
        self.assertIn("compile FAILED", logs["summary"])

    def test_headline_failure_cannot_pass_or_suppress_other_evidence(self):
        for inputs in ({"axiom": "sorryAx"}, {"failures": ["HasseCoverHeadline"]}):
            with self.subTest(inputs=inputs):
                _, logs = self.simulate(**inputs)
                for marker in ("headline FAILED", "audit PASSED", "kernel PASSED", "execution PASSED"):
                    self.assertIn(marker, logs["summary"])
                self.assertNotIn("kernel replay passed.", logs["summary"])

    def test_clean_named_theorems_do_not_replace_a_closure_audit(self):
        totals = "2 modules, 8000 stored entries, 7000 declarations, 5000 theorem entries\n"
        for report in ([], [totals], [totals, "Axiom union [propext, sorryAx]\n"],
                       [totals.replace("2 modules", "1 modules"), "Axiom union [propext]\n"]):
            with self.subTest(report=report):
                _, logs = self.simulate(headline_audit=report)
                self.assertIn("headline FAILED", logs["summary"])
                self.assertIn("headline replay PASSED", logs["summary"])
                self.assertIn("audit PASSED", logs["summary"])
                self.assertNotIn("kernel replay passed.", logs["summary"])

    def test_headline_exclusions_must_survive_the_full_audit(self):
        for owner, name in [("M0", "earlier"), ("M1", "helper"), ("M2", "helper")]:
            with self.subTest(owner=owner, name=name):
                _, logs = self.simulate(headline_audit=[
                    "2 modules, 8000 stored entries, 7000 declarations, 5000 theorem entries\n",
                    "Replay scope 6999 eligible, 1 recursive companions\n",
                    f"Replay companion {owner} {name}._unsafe_rec\n",
                    "Axiom union [propext]\n"])
                if owner == "M2":
                    self.assertIn("headline FAILED", logs["summary"])
                else:
                    self.assertIn("headline PASSED", logs["summary"])
                    self.assertIn("audit FAILED (headline replay exclusions changed", logs["summary"])
                self.assertNotIn("kernel replay passed.", logs["summary"])

    def test_kernel_failure_still_runs_next_batch_and_execution(self):
        _, logs = self.simulate(["kernel-M0"])
        self.assertIn("headline replay FAILED", logs["summary"])
        self.assertNotIn("Matched kernel replay: M0", logs["kernel"])
        self.assertIn("fixture kernel-M2", logs["kernel"])
        self.assertIn("kernel FAILED", logs["summary"])
        self.assertNotIn("kernel PASSED", logs["summary"])
        self.assertIn("execution PASSED", logs["summary"])

    def test_late_batch_failure_preserves_early_and_later_batches(self):
        _, logs = self.simulate(["kernel-M2"], size=19)
        self.assertIn("headline replay PASSED", logs["summary"])
        self.assertIn("Matched kernel replay: M0 M1\n", logs["kernel"])
        self.assertNotIn("Matched kernel replay: M2", logs["kernel"])
        self.assertIn("Matched kernel replay: M18\n", logs["kernel"])
        self.assertIn("kernel FAILED", logs["summary"])
        self.assertIn("execution PASSED", logs["summary"])

    def test_kernel_zero_exit_requires_exact_module_list(self):
        expected = ["M0", "M1"]
        for names in ([], expected[1:], expected + ["M0"], ["M16", *expected[1:]],
                      [*expected, "Other"], ["M0 with --fresh", *expected[1:]]):
            with self.subTest(names=names):
                _, logs = self.simulate(replay=names)
                self.assertIn("kernel FAILED", logs["summary"])
                self.assertNotIn("Matched kernel replay: M0", logs["kernel"])
                self.assertIn("Matched kernel replay: M2", logs["kernel"])
                self.assertIn("execution PASSED", logs["summary"])
                self.assertNotIn("kernel replay passed.", logs["summary"])

    def test_execution_failure_preserves_kernel_evidence(self):
        _, logs = self.simulate(["HasseCoverChecks"])
        self.assertIn("kernel PASSED", logs["summary"])
        self.assertIn("execution FAILED", logs["summary"])
        self.assertIn("fixture HasseCoverChecks", logs["execution"])

    def test_bad_audit_and_replay_logs(self):
        _, logs = self.simulate(invalid=["fixture HasseCoverAudit", "fixture HasseCoverChecks"])
        self.assertIn("audit FAILED", logs["summary"])
        self.assertIn("kernel PASSED", logs["summary"])
        self.assertIn("execution FAILED", logs["summary"])
        self.assertNotIn("kernel replay passed.", logs["summary"])

    def test_failed_dependency(self):
        calls, logs = self.simulate(["M0"])
        self.assertNotIn("M1", calls)
        self.assertIn("M16", calls)
        self.assertIn("compile FAILED", logs["summary"])
        self.assertEqual(set(logs), {"summary", "compile", "kernel"})
        self.assertEqual(calls[-1], "kernel-M2")
        self.assertIn("failed ['M0'], blocked ['M1']", logs["summary"])
        self.assertIn("execution SKIPPED (missing ['M0', 'M1'])", logs["summary"])
        self.assertIn("15 of 17 modules", logs["summary"])
        self.assertIn("kernel PARTIAL (15 compiled modules replayed)", logs["summary"])
        self.assertNotIn("kernel PASSED", logs["summary"])
        self.assertNotIn("kernel replay passed.", logs["summary"])
        self.assertEqual(re.findall(r"^replaying (\S+)$", logs["kernel"], re.M),
                         [f"M{i}" for i in reversed(range(2, 17))])

    def test_partial_replay_failure(self):
        _, logs = self.simulate(["M0", "kernel-M2"])
        self.assertIn("compile FAILED", logs["summary"])
        self.assertIn("kernel FAILED", logs["summary"])
        self.assertNotIn("Matched kernel replay:", logs["kernel"])

    def test_no_fresh_objects(self):
        calls, logs = self.simulate([f"M{i}" for i in range(17)])
        self.assertEqual(set(logs), {"summary", "compile"})
        self.assertFalse(any(cmd.startswith("kernel-") for cmd in calls))
        self.assertIn("0 of 17 modules", logs["summary"])
        self.assertNotIn("PASSED", logs["summary"])

    def test_changed_inputs_invalidate_completed_run(self):
        for item in ["HEAD", "M0.lean", "mathlib"]:
            with self.subTest(item=item):
                _, logs = self.simulate(drift=item)
                self.assertIn("execution PASSED", logs["summary"])
                self.assertIn(f"changed during verification: ['{item}']", logs["summary"])
                self.assertNotIn("kernel replay passed.", logs["summary"])

    def test_wrong_checkout_blocks_compilation(self):
        calls, logs = self.simulate(bad_pin=True)
        self.assertEqual(calls, [])
        self.assertIn("mathlib: FAILED", logs["summary"])


class ResourceTests(TestCase):
    @skipUnless(sys.platform == "linux", "Linux wait4 units")
    def test_process_log_and_status(self):
        run = driver["run_logged"]
        with TemporaryDirectory(prefix="hasse-usage-") as tmp, redirect_stdout(StringIO()):
            log = Path(tmp) / "compile.log"
            for code in (0, 1, 19):
                args = [sys.executable, "-B", "-c", f"print('proof'); raise SystemExit({code})"]
                if code:
                    with self.assertRaises(subprocess.CalledProcessError) as error:
                        run(args, os.environ, log, capture=True)
                    self.assertEqual(error.exception.returncode, code)
                else:
                    self.assertEqual(run(args, os.environ, log, capture=True), "proof\n")
            data = log.read_text()
            rows = re.findall(r"^Resources exit=(\d+) elapsed_s=[0-9.]+ user_s=[0-9.]+ "
                              r"system_s=[0-9.]+ maxrss_kib=(\d+)$", data, re.M)
            self.assertEqual([int(code) for code, _ in rows], [0, 1, 19])
            self.assertTrue(all(int(peak) > 0 for _, peak in rows))

    @skipUnless(sys.platform == "linux", "Linux wait4 signal handling")
    def test_signal_keeps_negative_status(self):
        proc = type("Child", (), {"pid": 77, "returncode": None})()
        usage = type("Usage", (), {"ru_maxrss": 4096, "ru_utime": 0.125, "ru_stime": 0.5})()
        with patch("os.wait4", return_value=(77, 9, usage)) as wait, \
                patch("time.monotonic", return_value=10.25):
            line = driver["collect_usage"](proc, 10)
            self.assertIsNone(driver["collect_usage"](proc, 10))
            wait.assert_called_once_with(77, 0)
        self.assertEqual(proc.returncode, -9)
        self.assertEqual(line, "Resources exit=-9 elapsed_s=0.250 user_s=0.125 "
                               "system_s=0.500 maxrss_kib=4096\n")


class InputTests(TestCase):
    def test_source_rejects_explicit_replay_exclusions(self):
        with TemporaryDirectory(prefix="hasse-source-") as tmp:
            path = Path(tmp) / "Example.lean"
            path.write_text('/- partial -/ def s := "unsafe"\n')
            driver["source"](path)
            for flag in ("partial", "unsafe"):
                path.write_text(f"private {flag} def f : Nat := 0\n")
                with self.assertRaisesRegex(ValueError, f"unexpected {flag}"):
                    driver["source"](path)

    def test_bit_comparisons_follow_independent_proofs(self):
        graph = {"HasseEdgeProof63": ["seed"], "later": ["HasseEdgeProof63"],
                 "top": ["seed"], "seed": [], "clock": ["top"], "end": ["later", "clock"]}
        with patch.dict(build.__globals__, HEADLINES={"top": {}}):
            self.assertEqual(driver["compile_order"](graph),
                             ["seed", "top", "clock", "HasseEdgeProof63", "later", "end"])

    def test_closed_priority_group_preserves_order_with_shared_dependencies(self):
        graph = {"other": [], "shared": [], "top": ["left", "right"],
                 "left": ["shared"], "right": ["shared"], "later": ["other", "left"]}
        with patch.dict(build.__globals__, HEADLINES={"top": {}}):
            self.assertEqual(driver["compile_order"](graph),
                             ["shared", "left", "right", "top", "other", "later"])

    def test_headline_driver_uses_audited_targets_and_dependency_closures(self):
        with redirect_stdout(StringIO()):
            order, graph, requests = driver["plan"]()
        roots = driver["HEADLINES"].keys()
        priority = driver["dependency_closure"](graph, roots)
        self.assertEqual({file.stem for file in order[:len(priority)]}, priority)
        ready = set()
        for file in order:
            self.assertTrue(ready.issuperset(graph[file.stem]), file.stem)
            ready.add(file.stem)
        self.assertEqual(ready, graph.keys())
        code, names = driver["headline_driver"](roots, priority)
        self.assertEqual(driver["imports"](code), list(roots))
        def minimum(owners):
            return sum(proof for f in order if f.stem in owners
                       for _, proof in driver["declarations"](driver["source"](f)))
        self.assertEqual(driver["audit_guard"](code), f"theorems ≥ {minimum(priority)}")
        owners = re.search(r"let names : List Name := \[([^]]+)\]", code)[1]
        self.assertEqual(re.findall(r"`(\w+)", owners), sorted(priority))
        self.assertIn("let deps ← Lean.collectAxioms ci.name", code)
        self.assertIn("Owned {m} {ci.isTheorem} {deps.toList} {ci.name}", code)
        self.assertIn("unless allowed.contains a do throwError", code)
        self.assertIn("unless seen.size == names.length", code)
        self.assertEqual(code.count("#eval"), 1)
        self.assertEqual(len(names), len(set(names)))
        self.assertTrue(set(names) <= set(requests))
        self.assertEqual(names, re.findall(r"^#print axioms (\S+)", code, re.M))
        self.assertEqual(len(names), code.count("example : "))
        self.assertEqual(len(names), 12)
        self.assertEqual(code.count("(M = pairedMachine ∨ M = adaptiveMachine) →"), 2)
        self.assertIn("(adaptiveFactor k * 2 * ((encodeInput I).length+1)^4)", code)
        self.assertIn("HasseCounting.Exec.countBits (encodeInput I)", code)
        self.assertIn("Nonempty (M.tm.Γ i ≃ Bool)", code)
        self.assertIn("if ci.isUnsafe then throwError", code)
        self.assertIn("if ci.isPartial then", code)
        self.assertIn("original.safety == .safe && env.getModuleIdxFor? base == some idx", code)
        for root, stem in driver["RAW_MACHINES"].items():
            scope = driver["dependency_closure"](graph, [root])
            source, proofs = driver["headline_driver"]([root], scope)
            self.assertEqual(driver["audit_guard"](source), f"theorems ≥ {minimum(scope)}")
            prefix = driver["SWEEP"]+"."+stem
            self.assertEqual(proofs[-2:], [prefix+"Factor_prim", prefix+"Machine_raw"])
            self.assertIn(f"example : Nat.Primrec {prefix}Factor := {prefix}Factor_prim", source)
            self.assertIn(f"TM2OutputsInTime {prefix}Machine.tm (encodeInput I)", source)
            self.assertIn(f"({prefix}Factor k * 4 * (encodeInput I).length^4)) := {prefix}Machine_raw", source)
            self.assertIn("(some (encodeCount (HasseVertexCoverFPT.count I)))", source)
            self.assertEqual(source.count("TM2OutputsInTime"), 1)
        self.assertIn("example : HasseVertexCoverFPT.HasseCoverCountingFPT := "
                      "HasseCounting.Stack.SampleSweep.countingFPT\n", code)
        self.assertIn("example : HasseVertexCoverFPT.BooleanTime 4 := "
                      "HasseCounting.Stack.SampleSweep.adaptiveCountingTime\n", code)
        scope = driver["dependency_closure"](graph, ["HassePairedEntry"])
        self.assertIn("VertexCoverFPTTarget", scope)
        self.assertNotIn("HassePairedRun", scope)

    def test_source_scope_and_membership(self):
        with patch.dict(build.__globals__, git_head=lambda _: "commit"):
            state = driver["source_state"]()
        self.assertEqual(state["HEAD"], "commit")
        sources = state["sources"]
        for path in [driver["AUDIT"], driver["CHECKS"], driver["HALT"], driver["REPORT"] / "check-machine.py",
                     driver["REPORT"] / "check_drain.py", driver["REPORT"] / "check_entry.py",
                     driver["LEAN"] / "lake-manifest.json", driver["REPORT"] / "check_empty_clock.py",
                     driver["REPORT"] / "check_column_index.py", driver["REPORT"] / "check_scan_replay.py",
                     driver["REPORT"] / "check_scan_interiors.py",
                     driver["REPORT"] / "check_unit_packets.py",
                     driver["REPORT"] / "check_gap_partition.py", driver["REPORT"] / "check_middle_cycles.py",
                     driver["REPORT"] / "check_middle_gaps.py", driver["REPORT"] / "check_middle_slices.py",
                     driver["REPORT"] / "check_column_fringes.py", driver["REPORT"] / "check_outside_gaps.py",
                     driver["REPORT"] / "check_gap_frequencies.py",
                     driver["REPORT"] / "check_outside_order.py", driver["REPORT"] / "check_column_runs.py",
                     driver["REPORT"] / "check_gap_runs.py",
                     driver["REPORT"] / "check_tile_slices.py", driver["REPORT"] / "check_unit_slices.py",
                     driver["REPORT"] / "check_fringe_order.py", driver["REPORT"] / "check_order_words.py",
                     driver["REPORT"] / "check_gap_order.py", driver["REPORT"] / "check_sample_order.py",
                     driver["REPORT"] / "check_step_front.py", driver["REPORT"] / "check_last_rows.py",
                     driver["REPORT"] / "check_guided.py", driver["REPORT"] / "check_first_rows.py",
                     driver["REPORT"] / "check_band_states.py", driver["REPORT"] / "check_penultimate_rows.py",
                     driver["REPORT"] / "check_address_tags.py", driver["REPORT"] / "check_tag_pattern.py",
                     driver["REPORT"] / "check_issued_ranges.py", driver["REPORT"] / "check_gap_replay.py",
                     driver["REPORT"] / "check_width_ledger.py", driver["REPORT"] / "check_width_packets.py",
                     driver["REPORT"] / "check_width_stream.py", driver["REPORT"] / "check_width_stream.js",
                     driver["REPORT"] / "check_width_polynomials.py", driver["REPORT"] / "check_guide_files.py",
                     driver["REPORT"] / "check_double_lanes.py",
                     driver["REPORT"] / "check_div_gap.c", driver["REPORT"] / "check_div_gaps.py",
                     driver["REPORT"] / "check_div_receipts.py", driver["REPORT"] / "check_probe_slices.py",
                     driver["REPORT"] / "check_probe_replay.py", driver["REPORT"] / "check_probe_resume.py",
                     driver["REPORT"] / "check_probe_checkpoint.py", driver["REPORT"] / "check_probe_lean.py",
                     driver["REPORT"] / "check_probe_history.py", driver["REPORT"] / "check_probe_inputs.py",
                     driver["REPORT"] / "check_live_dispatch.py", driver["REPORT"] / "check_order_tables.py",
                     driver["REPORT"] / "check_final_order.py",
                     driver["REPORT"] / "check_final_probes.py", driver["REPORT"] / "check_final_receipts.py",
                     driver["REPORT"] / "check_zero_prefix.py", driver["REPORT"] / "check_zero_prefix.c",
                     driver["REPORT"] / "check_zero_pairs.py", driver["REPORT"] / "check_zero_pairs.c",
                     driver["REPORT"] / "check_clock_lean.py", driver["REPORT"] / "check_edge_scalar.c",
                     driver["REPORT"] / "check_clock_queue.py", driver["REPORT"] / "check_edge_residues.c",
                     driver["REPORT"] / "check_zero_restore.c", driver["REPORT"] / "check_zero_finish.py",
                     driver["REPORT"] / "check_edge_orbits.c", driver["REPORT"] / "check_edge_low128.c",
                     driver["REPORT"] / "check_edge_low256.c", driver["REPORT"] / "check_edge_sweep.c",
                     driver["REPORT"] / "check_edge_balance.c",
                     driver["REPORT"] / "check_zero_union.py", driver["REPORT"] / "check_point_move.py",
                     driver["REPORT"] / "check_point_copy.py", driver["REPORT"] / "check_product_probe.py",
                     driver["REPORT"] / "check_double_steps.py", driver["REPORT"] / "check_double_steps.c",
                     driver["REPORT"] / "check_cube_rows.py", driver["REPORT"] / "check_cube_rows.c",
                     driver["REPORT"] / "check_word_runs.py", driver["REPORT"] / "check_word_path.py",
                     *driver["REPORT"].glob("check_paired*.py"),
                     *driver["REPORT"].glob("check_edge*.py"), *driver["REPORT"].glob("check_grid*.py"),
                     *(p for tree in driver["TREES"] for p in tree.glob("*.lean"))]:
            key = str(path.relative_to(driver["LEAN"].parent))
            self.assertEqual(sources[key], sha256(path.read_bytes()).hexdigest())
        before = {**state, "packages": {}}
        after = {**before, "sources": dict(sources)}
        del after["sources"]["lean/HasseCoverAudit.lean"]
        after["sources"]["new.lean"] = "added"
        self.assertEqual(driver["changed_inputs"](before, after),
                         ["lean/HasseCoverAudit.lean", "new.lean"])

    def test_resolved_library_precedence_and_missing_metadata(self):
        manifest = {"packagesDir": ".lake/packages", "packages": [
            {"type": "git", "name": "mathlib", "rev": "expected"}]}
        with TemporaryDirectory(prefix="hasse-libs-") as tmp, \
                patch("subprocess.check_output", side_effect=["actual\n", " M file\n"]):
            lib = Path(tmp) / "shared/.lake/build/lib/lean"
            lib.mkdir(parents=True)
            (lib / "Mathlib.olean").touch()
            (lib.parents[3] / ".git").touch()
            link = Path(tmp) / "link"
            link.symlink_to(lib, target_is_directory=True)
            external = Path(tmp) / "external"
            external.mkdir()
            (external / "Mathlib.olean").touch()
            resolve = driver["package_state"]
            info = resolve(manifest, os.pathsep.join(map(str, [link, external])))["mathlib"]
            self.assertEqual(info, {"pin": "expected", "HEAD": "actual", "tracked_changes": True,
                                    "library": str(lib.resolve())})
            other = resolve(manifest, os.pathsep.join(map(str, [external, link])))["mathlib"]
            self.assertIsNone(other["HEAD"])
            self.assertEqual(other["library"], str(external.resolve()))


class ReceiptTests(TestCase):
    def test_scoped_logs(self):
        script = (driver["REPORT"] / "check.sh").read_text()
        modules = re.search(r"^modules=\(([^)]+)\)", script, re.M)[1].split()
        check = driver["check_scoped_logs"]
        with TemporaryDirectory(prefix="hasse-scoped-") as tmp:
            root = Path(tmp)
            count = 0
            for name in modules:
                requests = driver["local_requests"](driver["REPORT"] / f"{name}.lean")
                rows = []
                for proof, full in requests.items():
                    # Exercise both report forms. The ratio is synthetic.
                    full = proof if count % 2 else full
                    answer = ("does not depend on any axioms" if count < 2
                              else "depends on axioms: [propext, Quot.sound]")
                    rows.append(f"'{full}' {answer}\n")
                    count += 1
                (root / f"{name}.log").write_text("".join(rows))
            out = StringIO()
            with redirect_stdout(out):
                check(root, modules)
            self.assertEqual(count, 209)
            self.assertIn("209 reports across 40 modules (207 with dependencies, 2 without)", out.getvalue())
            with self.assertRaises(ValueError):
                check(root, modules[:-1])
            first = root / f"{modules[0]}.log"
            data = first.read_text()
            for invalid in (data.split("\n", 1)[1], data + data,
                            data.replace("propext", "sorryAx"),
                            re.sub(r"^'", "'Unrelated.", data, count=1),
                            data + "'Unexpected' does not depend on any axioms\n"):
                first.write_text(invalid)
                with self.assertRaises(ValueError):
                    check(root, modules)

    def test_combined_audit(self):
        # Use all current declaration names to exercise the same spelling
        # and namespace patterns as the Lean driver, with synthetic results.
        requests = re.findall(r"^#print axioms (\S+)", driver["AUDIT"].read_text(), re.M)
        reports = [f"'{name}' does not depend on any axioms" for name in requests]
        reports[0] = f"'{requests[0]}' depends on axioms: [propext, Classical.choice]"
        totals = "2 modules, 8000 stored entries, 7000 declarations, 5000 theorem entries"
        totals += "\nReplay scope 6998 eligible, 2 recursive companions"
        totals += "\nReplay companion M0 a._unsafe_rec\nReplay companion M1 b._unsafe_rec"
        union = "Axiom union [Classical.choice, Quot.sound, propext]"
        check = driver["check_summary"]
        with redirect_stdout(StringIO()):
            check("\n".join([totals, union, *reports]), requests, {"M0", "M1"})
        for header in ([totals], [union], [totals, totals, union], [totals, union, union],
                       [totals.replace("2 modules", "1 modules"), union],
                       [totals.replace("8000", "1000"), union],
                       [totals.split("\n")[0], union],
                       [totals.replace("6998", "6999"), union],
                       [totals.replace("b._unsafe_rec", "a._unsafe_rec"), union],
                       [totals.replace("b._unsafe_rec", "b"), union],
                       [totals.replace("M1", "M2"), union],
                       [totals.rsplit("\n", 1)[0], union],
                       [totals, "Axiom union [propext]"],
                       [totals, "Axiom union [propext, Classical.choice, sorryAx]"]):
            with self.subTest(header=header), self.assertRaises(ValueError):
                check("\n".join([*header, *reports]), requests, {"M0", "M1"})
        for replacement in ([], [reports[0], reports[0]],
                            [reports[0].replace("propext", "sorryAx")],
                            ["'Unexpected' does not depend on any axioms"]):
            with self.subTest(first=replacement), self.assertRaises(ValueError):
                check("\n".join([totals, union, *replacement, *reports[1:]]), requests, {"M0", "M1"})

    def test_missing_or_duplicate_check(self):
        messages = re.findall(r'^  IO[.]println "([^"]+)"$', driver["CHECKS"].read_text(), re.M)
        self.assertEqual(len(messages), 37)
        check = driver["check_markers"]
        check("\n".join(messages))
        for i, message in enumerate(messages):
            with self.assertRaises(ValueError):
                check("\n".join(messages[:i] + messages[i+1:]))
            with self.assertRaises(ValueError):
                check("\n".join(messages + [message]))

    def test_full_width_clocks(self):
        lag = run_path(str(Path(__file__).with_name("check_lagrange.py")))
        with redirect_stdout(StringIO()):
            lag["polynomial_check"]()
            rows = list(lag["predictions"]())
        self.assertEqual(len(rows), 10)
        self.assertIn("h 2 n 3 retained 60555267", rows[7])
        self.assertEqual(len(rows[7].split()[-1].rstrip(".")), 745)
        self.check_formula_rows("Reconstruction", rows)

    def test_production_formulas(self):
        prod = run_path(str(Path(__file__).with_name("check_production.py")))
        with redirect_stdout(StringIO()):
            prod["check_source"]()
            prod["check_growth"]()
            rows = list(prod["predictions"]())
        self.assertIn("h 2 n 3 sum 1833470271553545 cleanup 80599164337", rows[7])
        self.assertIn("gridBound 68870223655996457889316265224255939930461322.", rows[7])
        self.check_formula_rows("Production", rows)

    def test_grid_clocks(self):
        grid = run_path(str(Path(__file__).with_name("check_grid.py")))
        grid["check_source"]()
        rows = list(grid["predictions"]())
        self.assertEqual(rows[0], "Grid h 0 n 0 ticks 758147.")
        self.assertEqual(rows[-1], "Grid filter 3 ticks 18641 mask 0.")
        self.check_formula_rows("Grid", rows)

    def test_size_clocks(self):
        growth = run_path(str(Path(__file__).with_name("check_grid_growth.py")))
        rows = list(growth["predictions"]())
        self.assertEqual(rows[7], "Sizes h 2 n 3 points 60555268 bits 666108796 "
                                  "ticks 1652296408 next 1652296435.")
        self.check_formula_rows("Sizes", rows)

    def test_antichain_clocks(self):
        model = run_path(str(Path(__file__).with_name("check_empty_clock.py")))
        model["check_price"]()
        model["check_numerals"]()
        model["check_polynomial"]()
        rows = list(model["predictions"]())
        self.assertEqual(rows[0], "Antichain n 0 paired 54806021878359603266699481585837885 adaptive 168.")
        self.check_formula_rows("Antichain", rows)

    def test_edge_components(self):
        model = run_path(str(Path(__file__).with_name("check_edge_parts.py")))
        with redirect_stdout(StringIO()):
            model["check_minors"](2, 153)
            model["check_minors"](10, 3741)
            model["check_levels"]()

    def test_affine_grid_sums(self):
        model = run_path(str(Path(__file__).with_name("check_edge_inspections.py")))
        for n in (0, 1, 2, 7, 37, 256):
            for a in (0, 1, 2, 11, 60_466_176):
                for b in (0, 1, 6, 903):
                    values = [a*i+b for i in range(n)]
                    self.assertEqual(model["bit_sum"](n, a, b), sum(x.bit_count() for x in values))
                    for m in (1, 2, 3, 5, 128, 1009):
                        self.assertEqual(model["floors"](n, m, a, b), sum(x//m for x in values))

    def test_edge_visit_batches(self):
        model = run_path(str(Path(__file__).with_name("check_edge_inspections.py")))
        with redirect_stdout(StringIO()):
            rows = list(model["predictions"](model["check"]()))
        self.check_formula_rows("EdgeVisits", rows, count=256)
        # Preserve the aggregate. The individual rows must still match.
        changed = rows.copy()
        changed[0] = rows[0].replace("16802", "16803")
        changed[1] = rows[1].replace("29351", "29350")
        with self.assertRaises(ValueError):
            driver["check_formulas"]("\n".join(changed), "EdgeVisits", rows, count=256)

    def test_edge_tail_batches(self):
        model = run_path(str(Path(__file__).with_name("check_edge_tails.py")))
        with redirect_stdout(StringIO()):
            batches = model["check"]()
        self.assertTrue(all(len(batch) == 6 for batch in batches))
        rows = list(model["predictions"](batches))
        self.check_formula_rows("EdgeTails", rows, count=256)
        # Shift one unit between batches in each column, preserving all totals.
        for j in range(6):
            altered = [list(batch) for batch in batches]
            altered[0][j] += 1
            altered[1][j] -= 1
            output = "\n".join(model["predictions"](altered))
            with self.subTest(column=j), self.assertRaises(ValueError):
                driver["check_formulas"](output, "EdgeTails", rows, count=256)

    def test_parallel_bit_counts(self):
        model = run_path(str(Path(__file__).with_name("check_edge_tails.py")))
        count = model["parallel_count"]
        for x in range(65536):
            self.assertEqual(count(1, x), x.bit_count())
        for n in (0, 1, 2, 3, 7, 64, 511, 4096):
            full = (1 << (32*n))-1
            for x in (0, 1, full, full+1, full//3, full//65537):
                self.assertEqual(count(n, x), x.bit_count())
        self.assertEqual(count(2**27, 0xFAB), 9)
        self.check_formula_rows("EdgePacked", list(model["packed_predictions"]()), count=5)

    def test_geometric_initializer_and_clipping(self):
        model = run_path(str(Path(__file__).with_name("check_edge_certificates.py")))
        for p in ((1,), (0, -5, 3), (4, -8, -19, 5), (2, 0, 7, -3, 0, -6, 9)):
            for s in (0, 4, 41):
                for w in (1, 7, 100):
                    for n in (0, 1, 7, 16, 19):
                        packed = sum(model["at"](p, s+i) << (w*i) for i in range(n))
                        self.assertEqual(model["geometric"](p, s, n, w), packed)
        for size in (0, 1, 41, model["STEP"], 16*model["STEP"]-127, 16*model["STEP"]+3):
            job = ((3, 0, 1), 4, 3+size)
            cursor = 4
            for i in range(16):
                a, b = model["bounds"](job, i)
                self.assertEqual(cursor, a)
                self.assertLessEqual(a, b)
                cursor = b
            self.assertEqual(cursor, size+4)
        p = (0, -5, 3)
        for n in (0, 1, 16, 128, 131):
            for block in (1, 16, 19, 16384):
                self.assertEqual(model["interval"]((p, 2, 200), 3, 3+n, block),
                                 sum(model["at"](p, t).bit_count() for t in range(3, 3+n)))

    def test_slice_encoding(self):
        model = run_path(str(Path(__file__).with_name("check_edge_certificates.py")))
        parts = [0, (1 << 29)-1, *range(14)]
        word = model["encode"](parts)
        self.assertEqual(model["unpack"](word), parts)
        with self.assertRaises(AssertionError):
            model["encode"](parts[:-1])
        with self.assertRaises(AssertionError):
            model["encode"]([1 << 29] + parts[1:])
        with self.assertRaises(AssertionError):
            model["unpack"](word | (1 << (29*16)))

    def test_positive_certificate_sources(self):
        model = run_path(str(Path(__file__).with_name("check_edge_certificates.py")))
        rows = model["ordered"]()
        amounts = model["read"](rows)
        with redirect_stdout(StringIO()):
            model["compare"](rows, amounts)
            order, graph, _ = driver["plan"]()
        self.assertEqual(len(amounts), 9970)
        self.assertEqual(sum(map(len, rows)), 10107)
        self.assertEqual(order[-66].stem, "HasseEdgeProof63")
        self.assertEqual(order[-1].stem, "HasseEdgeExact")
        self.assertIn("HasseEdgePositiveTotal", graph["HasseEdgeExact"])
        # Keep the row total unchanged but move a bit between two slices.
        # Exact source comparison must still reject the altered certificate.
        job, = rows[252]
        parts = amounts[job].copy()
        # The low-import computation must use exactly the group-63 input.
        self.assertEqual(rows[253:], [[], [], []])
        coeffs, lo, hi = job
        self.assertEqual((lo, hi), (2, 60555268))
        block = (driver["REPORT"] / "HasseEdgeBlock252.lean").read_text()
        sums = (driver["REPORT"] / "HasseEdgeRange252.lean").read_text()
        self.assertIn(str(list(coeffs)), block)
        self.assertIn(f"0x{model['encode'](parts):x}", sums)
        entries = re.findall(r": slice (\d+) = (\d+) :=", block+sums)
        self.assertEqual([(int(i), int(n)) for i, n in entries], list(enumerate(parts)))
        self.assertEqual(sum(parts), 6150368727)
        parts[0] += 1
        parts[1] -= 1
        with redirect_stdout(StringIO()), self.assertRaisesRegex(AssertionError, "HasseEdgeProof"):
            model["compare"](rows, {**amounts, job: parts})

    def test_signed_clipped_valuations(self):
        model = run_path(str(Path(__file__).with_name("check_edge_tails.py")))
        # Count divisible powers directly, including all k powers for a zero.
        for k in (0, 1, 3, 7, 16, 318):
            def clipped(x):
                return sum(x % (1 << j) == 0 for j in range(1, k+1))

            for x in (0, 1, -1, 64, -96, 2**317, -2**318, 2**319):
                self.assertEqual(model["depth"](k, x), clipped(x))
            for p in ((-96,), (0, -1), (-4, 2), (0, -4, 2), (6, -11, 6, -1),
                      (-8, 0, -16, 0, 4), (0, -1, 0, 0, 0, 1)):
                values = [sum(c*i**j for j, c in enumerate(p)) for i in range(32)]
                for n in (0, 1, 2, 3, 13, 32):
                    with self.subTest(coefficients=p, n=n, k=k):
                        self.assertEqual(model["dyadic"](p, n, k), sum(map(clipped, values[:n])))

    def test_edge_advance_prices(self):
        model = run_path(str(Path(__file__).with_name("check_edge_advance.py")))
        model["check"]()
        rows = list(model["predictions"]())
        self.assertEqual([len(row.split()[-1].rstrip(".")) for row in rows], [1036, 1037, 1037])
        self.check_formula_rows("EdgeAdvance", rows, count=3)
        prices = model["read_prices"]()
        for name in prices:
            args, (expr,) = prices[name]
            altered = {**prices, name: (args, [expr + " + 1"])}
            with self.subTest(name=name), self.assertRaises(AssertionError):
                model["check_prices"](altered)

    def test_edge_advance_samples(self):
        model = run_path(str(Path(__file__).with_name("check_edge_advance.py")))
        stored = model["stored"]

        def altered(name, key):
            values = stored(name, key)
            if key == "samples":
                a, b, c = values[0]
                values[0] = (b, a, c)
            return values

        with patch.dict(model["check"].__globals__, stored=altered), self.assertRaises(AssertionError):
            model["check"]()

    def test_large_edge_masks(self):
        model = run_path(str(Path(__file__).with_name("check_edge_masks.py")))
        with redirect_stdout(StringIO()):
            model["check"]()

    def test_edge_pivot_certificate(self):
        model = run_path(str(Path(__file__).with_name("check_edge_pivots.py")))
        data = model["certificate"]()
        rs, cs, matrix, lower, signs = data
        self.assertEqual((len(rs), len(cs)), (156, 152))
        self.assertEqual((sum(map(len, matrix)), sum(map(len, lower))), (630, 1238))
        self.assertEqual([len(signs[t]) for t in range(2, 6)], [42, 41, 42, 43])
        for name, rendered in model["sources"](*data):
            self.assertEqual((driver["REPORT"] / name).read_text(), rendered)
        steps = list(model["echelon"](model["matrix"]()))
        _, j, _, u = steps[-1]
        u[j] = tuple(-x for x in u[j])
        with self.assertRaises(AssertionError):
            model["check_product"](steps)

    def test_grid_increments(self):
        model = run_path(str(Path(__file__).with_name("check_grid_growth.py")))
        self.assertEqual(model["signs"](2), (7926, 1077, 2, 131))
        step = model["growth"](2, 3)
        self.assertEqual(step.grid, 35182631851768785451964120)
        self.assertEqual(step.extension, 11*(7926*60555268 + 1075))
        self.assertEqual(step.new_point, 5279579042494)
        # The three direct intervals independently contain the same
        # unknown three-label grid clock after translating back.
        interval = model["grid_interval"]
        low, high, failures = interval(2, 3)
        self.assertEqual(failures, 5)
        change = 0
        for n in [4, 5, 6]:
            change += model["growth"](2, n-1).grid
            a, b, f = interval(2, n)
            self.assertEqual(f, failures)
            low, high = max(low, a-change), min(high, b-change)
            self.assertLessEqual(low, high)

    def test_grid_valuation(self):
        grid = run_path(str(Path(__file__).with_name("check_grid.py")))
        for p in [(1,), (0, 1), (0, 0, 4), (6, -1, 1), (2, 1, 0, 1), (1, 2, 1)]:
            for lo, hi in [(1, 1), (1, 64), (2, 13), (1023, 1048)]:
                values = [grid["interp"].at(p, i) for i in range(lo, hi+1)]
                total = sum(len(bin(v))-len(bin(v).rstrip("0")) for v in values)
                self.assertEqual(grid["valuation_sum"](p, lo, hi), total)

    def test_short_solves(self):
        cost = run_path(str(Path(__file__).with_name("check_production.py")))["cost"]
        check = driver["check_short_solves"]
        points = "Short point solves by subtraction 72752850."
        roots = "Short recursive calls by subtraction 72729184."
        line = points+"\n"+roots
        end = 33144+72729184
        check(line, end, cost)
        for bad in ["", points, roots, line+"\n"+line, line.replace("184", "185"),
                    line.replace("850", "851"), line.replace("184", "0")]:
            with self.assertRaises(ValueError):
                check(bad, end, cost)
        with self.assertRaises(ValueError):
            check(line, end+1, cost)

    def test_wrong_consistent_unit_clock(self):
        # All subtractions agree with each other but the root is one tick too long.
        cost = run_path(str(Path(__file__).with_name("check_production.py")))["cost"]
        output = ("Short point solves by subtraction 72752851.\n"
                  "Short recursive calls by subtraction 72729185.")
        with self.assertRaises(ValueError):
            driver["check_short_solves"](output, 33144+72729185, cost)

    def test_one_edge_unit_clocks(self):
        model = run_path(str(Path(__file__).with_name("check_unit_clock.py")))
        rows = list(model["predictions"]())
        self.assertEqual([len(row.split()[-1].rstrip(".")) for row in rows], [732, 733, 733, 734])
        self.check_formula_rows("EdgeUnit", rows, count=4)

    def check_formula_rows(self, label, rows, *, count=10):
        def check(output, expected):
            driver["check_formulas"](output, label, expected, count=count)

        check("\n".join(rows), rows)
        altered = rows.copy()
        i = min(7, count-1)
        altered[i] = rows[i][:-2] + ("1." if rows[i].endswith("0.") else "0.")
        for bad in [rows[:-1], rows + rows[:1], rows[::-1], [], altered]:
            with self.assertRaises(ValueError):
                check("\n".join(bad), rows)
        with self.assertRaises(ValueError):
            check("", [])

    def test_projection(self):
        model = run_path(str(Path(__file__).with_name("check_projection.py")))
        rows = list(model["predictions"]())
        self.check_formula_rows("Projection", rows, count=6)
        self.assertEqual(rows[0], "Projection n 0 first 63 grid 758147 production "
                         "1063773052897491358313679453478261 reconstruction "
                         "53742248825462111908385802131601320 last 94 blocks 160 steps "
                         "54806021878359603266699481585837885 count 1 areas "
                         "1,109612043756719206533398963171675697,6,1.")
        self.assertIn("last 11239 blocks 13895", rows[-1])
        self.assertTrue(rows[-1].endswith(",756,28."))
        for row in rows:
            fields = row.removeprefix("Projection ").removesuffix(".").split()
            parts = dict(zip(fields[::2], fields[1::2], strict=True))
            self.assertEqual(sum(int(parts[key]) for key in
                                 ("first", "grid", "production", "reconstruction", "last")),
                             int(parts["steps"]))
            self.assertEqual(int(parts["first"])+int(parts["last"])+3, int(parts["blocks"]))
        for old, new in [("grid 758147", "grid 758148"), ("blocks 160 ", "blocks 161 "),
                         ("697,6,1.", "697,5,1."), ("count 120 areas", "count 119 areas")]:
            with self.assertRaises(ValueError):
                driver["check_formulas"]("\n".join(rows).replace(old, new), "Projection", rows, count=6)

    def test_caller_witnesses(self):
        model = run_path(str(Path(__file__).with_name("check_step_witness.py")))
        rows = list(model["predictions"]())
        self.check_formula_rows("Witness", rows, count=6)
        codes = [model["caller_codes"](n) for n in range(6)]
        self.assertEqual([(len(a), len(b)) for a, b in codes],
                         [(63, 94), (139, 235), (301, 670), (654, 1885),
                          (1363, 4846), (2653, 11239)])
        digits = []
        for left, right in codes:
            for z in left + right:
                while z > 1:
                    z, d = divmod(z, 5)
                    digits.append(d)
                self.assertEqual(z, 1)
        self.assertEqual((len(digits), digits.count(0)), (67998, 2462))
        text = driver["CHECKS"].read_text()
        for side, expected in zip(("Front", "Back"), codes[0], strict=True):
            raw, = re.findall(rf"def supplied{side} : List ℕ :=\s*\[([\d,\s]+)\]", text)
            self.assertEqual(list(map(int, raw.split(","))), expected)
        g, p, r = (int(re.search(rf"let {k} := (\d+)", text.split("def checkSupplied", 1)[1])[1])
                   for k in "gpr")
        self.assertEqual(g + p + r + 157, 54806021878359603266699481585837885)
        for old, new in (("before 6,", "before 7,"), ("after 168,", "after 169,"),
                         ("5,5,5,", "5,5,")):
            with self.assertRaises(ValueError):
                driver["check_formulas"]("\n".join(rows).replace(old, new, 1), "Witness", rows, count=6)

    def test_action_windows(self):
        model = run_path(str(Path(__file__).with_name("check_step_witness.py")))
        rows = list(model["window_rows"]())
        self.check_formula_rows("ActionWindows", rows, count=6)
        for n in range(6):
            probes = list(model["windows"](n))
            self.assertEqual([len(zs) for j, zs in probes], [15, 32, 17, 74, 58+n])
            self.assertEqual(probes[1][1], [7]*8 + [5, 39, 7, 8] + [199]*20)
            self.assertEqual(probes[2][1], [199]*8 + [5] + [39]*8)
            self.assertEqual(probes[3][1], [39]*8 + [5, 7] + [39, 8]*32)
            self.assertEqual(probes[4][1][:50+n], [7]*(49+n) + [5])
            self.assertEqual(probes[4][0]+n+50+len(model["caller_codes"](n)[1]), model["prices"](n)[0])
            self.assertTrue(all(j+len(zs) < k for (j, zs), (k, _) in zip(probes, probes[1:])))

    def test_copy_actions(self):
        model = run_path(str(Path(__file__).with_name("check_step_witness.py")))
        self.check_formula_rows("CopyActions", list(model["copy_rows"]()), count=6)
        tree = model["primitive"]("copyAll", "pw", "qw", "t1")
        for w in range(1, 129):
            runs = model["copy_runs"](w)
            self.assertEqual(runs, [(w, 199), (1, 5), (w, 39), (1, 5)])
            m = model["Witness"]([])
            m.stacks["pw"] = [True]*w
            m.run(tree)
            self.assertEqual(m.codes, [z for length, z in runs for _ in range(length)])
            self.assertEqual(m.contents(), {"pw": [True]*w, "qw": [True]*w})

    def test_affine_arithmetic(self):
        model = run_path(str(Path(__file__).with_name("check_affine.py")))
        self.assertEqual(model["dense_check"](), (48, 498648))
        for div, x, y, hist in model["wide"]():
            w = model["W"]
            self.assertEqual(hist[5], (3 if div else 2)*w+1)
            self.assertEqual(hist[6]+hist[7], w)
            if div:
                self.assertEqual((hist[28], hist[29]), (w-1, 1))
            elif x == -1 and y == 1:
                self.assertEqual((hist[793], hist[819]), (w*(w-1), (w-1)**2))

    def test_guided_arithmetic(self):
        from check_guided import dense_check
        self.assertEqual(dense_check(), (2004, 627794, 14))

    def test_guided_receipts(self):
        from check_guided import predictions
        rows = list(predictions())
        self.check_formula_rows("Guided", rows, count=4)
        halt = ("GuidedHalt n 0 count 1 steps 54806021878359603266699481585837885 "
                "runs 625957327019178971757.")
        check = driver["check_guided"]
        data = "\n".join(rows)
        check(data, full=False)
        check(data+"\n"+halt, full=True)
        with self.assertRaises(ValueError):
            check(data+"\n"+halt, full=False)
        for bad in ("", halt+"\n"+halt, halt.replace("757.", "756."),
                    halt.replace("count 1", "count 0"), halt.replace("885 ", "884 ")):
            with self.assertRaises(ValueError):
                check(data+"\n"+bad, full=True)

    def test_direct_configurations(self):
        from check_band_states import dense_check
        self.assertEqual(dense_check(), (2004, 627794))

    def test_lead_coverage(self):
        from check_paired_scans import lead_coverage, leads
        self.assertEqual(sum(lead_coverage(False).values()), 2304000)
        self.assertEqual(sum(lead_coverage(True).values()), 38776320)
        self.assertEqual(list(leads(False)), list(leads(True))[:600])

    def test_address_tags(self):
        from check_address_tags import dense_check, pick
        from check_affine import expand
        self.assertEqual(dense_check(), (488, 264664, 26488))
        # Ties on empty rows, repeated matches, unequal slopes and nonzero base.
        tiles = [(0, [(1, 9, 0)]), (5, []), (4, [(1, 0, 1), (2, 4, -1), (1, 2, 0)]),
                 (3, [(2, 0, 0)]), (3, [(1, 5, -2), (0, 0, 1)])]
        for tag in range(4):
            hits = [i+17 for i, z in enumerate(expand(tiles)) if z == tag]
            for j, expected in enumerate(hits + [None, None]):
                self.assertEqual(pick(tiles, tag, j, 17), expected)

    def test_transfer_order(self):
        from check_tag_pattern import dense_check, matches
        self.assertEqual(dense_check(), (488, 264664))
        # Vary the partition between two identical tags by one per row.
        row = [(0, 1, 0), (1, 1, 1), (1, 5, -1), (0, 1, 0), (2, 6, 0), (0, 1, 0)]
        plan = [(5, [(1, 0), (6, 1), (1, 0), (6, 2), (1, 0)])]
        self.assertTrue(matches(plan, [(5, row)]))
        self.assertFalse(matches(plan, [(5, row[::-1])]))  # same totals and run count
        self.assertFalse(matches(plan, [(5, row[:2]+[(1, 5, 0)]+row[3:])]))
        self.assertFalse(matches(plan, [(4, row)]))
        self.assertFalse(matches(plan, [(6, row)]))
        self.assertFalse(matches(plan, [(2, row), (1, [(0, 2, 0)]), (3, row)]))

    def test_transfer_order_receipts(self):
        from check_tag_pattern import predictions
        check = driver["check_transfer_order"]
        rows = list(predictions(True))
        self.assertEqual(rows[:4], list(predictions(False)))
        self.check_formula_rows("ColumnOrder", rows[:4], count=4)
        self.check_formula_rows("PairedOrder", rows[4:], count=5000)
        for full in (False, True):
            data = "\n".join(rows if full else rows[:4])
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
        for key in ("gap", "tag", "scans", "end"):
            with self.assertRaises(ValueError):
                check(data.replace(f" {key} ", f" {key} 1", 1), full=True)

    def test_address_receipts(self):
        from check_address_tags import predictions
        check = driver["check_address_tags"]
        rows = list(predictions(True))
        self.assertEqual(rows[:4], list(predictions(False)))
        for full in (False, True):
            lines = rows if full else rows[:4]
            data = "\n".join(lines)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for bad in (lines[:-1], lines+[lines[-1]], [lines[1], lines[0], *lines[2:]]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)
            fields = lines[-1][:-1].split()
            for i in (-1, -3, -5, -7):
                vals = fields[i].split(",")
                for j, val in enumerate(vals):
                    altered = fields.copy()
                    altered[i] = ",".join(vals[:j]+[str(int(val)+1)]+vals[j+1:])
                    with self.assertRaises(ValueError):
                        check(data.replace(lines[-1], " ".join(altered)+"."), full=full)

    def test_band_state_receipts(self):
        from check_band_states import predictions
        from check_paired_scans import leads
        wide = list(predictions())
        self.check_formula_rows("BandStates", wide, count=4)
        check = driver["check_band_states"]
        for full in (False, True):
            rows = list(leads(full))
            data = "\n".join(wide+rows)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for bad in (rows[:-1], rows+[rows[0]], [rows[1], rows[0], *rows[2:]]):
                with self.assertRaises(ValueError):
                    check("\n".join(wide+bad), full=full)
            for i in range(1, 5):
                fields = rows[0][:-1].split()
                fields[i] = str(int(fields[i])+1)
                with self.assertRaises(ValueError):
                    check(data.replace(rows[0], " ".join(fields)+"."), full=full)
            with self.assertRaises(ValueError):
                check(data.replace("probes 11.", "probes 10."), full=full)

    def test_first_row_coverage(self):
        from check_first_rows import coverage, rows
        self.assertEqual(coverage(False), (617651, 1397808596577880800))
        self.assertEqual(coverage(True), (10782913, 23525118680405346792))
        self.assertEqual(rows(True)[:251], rows(False))

    def test_first_row_dense(self):
        from check_affine import row, seed
        from check_column_index import Columns
        from check_first_rows import first_row
        for w in (19, 34):
            for div, x, y in [(False, -7, 5), (False, -1, -3), (False, 0, -1),
                              (False, 7, -4), (True, 7, 7), (True, 1, 1)]:
                c = Columns(div, w, x, y)
                receipt, n, grouped = first_row(0, c, 4)
                self.assertEqual(n+grouped, c.stride)
                _, _, low, *fields = receipt[:-1].split()
                words = []
                for field in fields:
                    if "*" not in field:
                        words.extend([int(field)]*(w-int(low)-4))
                    else:
                        for item in field.split(","):
                            z, length = map(int, item.split("*"))
                            words.extend([z]*length)
                _, issued = row(div, seed(x, y, w), dense=True)
                self.assertEqual(words, [z for z, _, _ in issued])

    def test_first_row_receipts(self):
        from check_first_rows import predictions
        check = driver["check_first_rows"]
        for full in (False, True):
            lines = list(predictions(full))
            data = "\n".join(lines)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for altered in (lines[:-1], lines+[lines[0]], lines[::-1]):
                with self.assertRaises(ValueError):
                    check("\n".join(altered), full=full)
            for i in (0, len(lines)-1):
                for j in range(1, len(lines[i].split())):
                    fields = lines[i].split()
                    fields[j] = "0"
                    with self.assertRaises(ValueError):
                        check(data.replace(lines[i], " ".join(fields)), full=full)

    def test_affine_boundaries(self):
        model = run_path(str(Path(__file__).with_name("check_affine.py")))
        rows = list(model["predictions"]())
        self.check_formula_rows("Affine", rows, count=6)
        self.assertEqual(rows[-2:], [
            "Affine paired records 49 terms 0 steps 1063773052897491358313679454236471.",
            "Affine paired records 49 terms 2 steps 3256448121114689258627894357599432."])
        check = driver["check_affine"]
        halt = "AffineHalt n 0 count 1 steps 54806021878359603266699481585837885."
        data = "\n".join(rows)
        check(data, full=False)
        check(data+"\n"+halt, full=True)
        for extra in ["", halt[:-2]+"4.", halt.replace("count 1", "count 0"), halt+"\n"+halt]:
            with self.assertRaises(ValueError):
                check(data+"\n"+extra, full=True)
        with self.assertRaises(ValueError):
            check(data+"\n"+halt, full=False)

    def test_paired_columns(self):
        import check_paired_columns as columns
        self.assertEqual(columns.check(), 474)
        # Include a first negative factor with a long nonconstant low part.
        for w, x, y in [(113, -12471, -877), (111, -91, 21257), (128, -83, 0)]:
            hist = columns.Counter()
            self.assertEqual(columns.multiply(hist, w, x, y), x*y)
            self.assertEqual(hist, columns.counts(columns.run(False, w, x, y, True)[1]))

    def test_paired_samples(self):
        import check_paired_samples as samples
        self.assertEqual(samples.check(), (31, 307383))

    def test_paired_reconstruction(self):
        import check_paired_full as paired
        self.assertEqual(paired.check_reconstruction(), 1381188)

    def test_paired_inventory(self):
        from check_paired_full import inventory
        out = {".output": [(1, 1)]}
        self.assertEqual(inventory({6: 1, 9: 1, 5: 1}, out), [1, 1, 0, 0, 1])
        for changed in ({6: 1, 8: 1, 5: 1}, {7: 1, 9: 1, 5: 1}, {6: 1, 9: 1, 2: 1}):
            with self.assertRaises(AssertionError):
                inventory(changed, out)

    def test_paired_action_receipts(self):
        import check_paired_full as paired
        from check_step_front import WORDS
        rows = list(paired.predictions(True))
        self.assertEqual(len(rows), 3)
        self.assertEqual({int(z) for z in re.findall(r" (\d+)\*", rows[2])}, WORDS)
        self.assertIn("terms 49 steps 54806021878359603266699481585837885 words ", rows[2])
        self.assertIn(" 29*50 ", rows[2])
        self.assertIn(" 899*1176 ", rows[2])
        self.assertTrue(rows[2].endswith(" 4749*9016."))
        check = driver["check_paired_actions"]
        # Share one model execution across the parser's negative tests.
        with patch.object(paired, "predictions", lambda full: rows if full else rows[:2]):
            check("\n".join(rows), full=True)
            check("\n".join(rows[:2]), full=False)
            # Move a single transition to a different bucket, conserving time.
            changed = rows[2].replace(" 29*50 ", " 29*49 ").replace(" 899*1176 ", " 899*1177 ")
            for bad in (rows[:2], rows+rows[-1:], rows[::-1], rows[:2]+[changed]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=True)
            with self.assertRaises(ValueError):
                check("\n".join(rows), full=False)

    def test_solo_receipt(self):
        check = driver["check_solo"]
        rows = driver["solo_predictions"]()
        self.assertEqual(rows[0], "SoloHalt n 0 count 1 steps 54806021878359603266699481585837885.")
        self.assertIn(" 29*50 ", rows[1])
        self.assertIn(" runs 625957327019178971757 ", rows[2])
        names = re.findall(r"^#print axioms (\S+)", driver["HALT"].read_text(), re.M)
        axioms = [f"'{name}' depends on axioms: [propext]" for name in names]
        receipt = "\n".join(axioms+rows)
        with patch.dict(check.__globals__, solo_predictions=lambda: rows):
            check(receipt)
            for bad in (rows, axioms+rows[:2], axioms+rows[::-1], axioms+rows+rows[1:],
                        axioms[1:]+rows, axioms+axioms+rows):
                with self.assertRaises(ValueError):
                    check("\n".join(bad))
            for key in ("propext", "count 1", "steps ", " 29*50 ", "runs ", "first ", "last "):
                with self.assertRaises(ValueError):
                    check(receipt.replace(key, key+"9", 1))

    def test_affine_focus(self):
        import check_affine_focus as model
        self.assertEqual(model.dense_check(), (618, 8627))
        rows = list(model.predictions())
        self.assertEqual(len(rows), 4)
        self.assertIn("at 5427413535190975414273037613749 words ", rows[0])
        self.assertIn("at 10854827070381947334024583781261 words ", rows[-1])
        self.assertIn(",793,28,793,", rows[-1])

    def test_paired_focus(self):
        import check_paired_focus as model
        self.assertEqual(model.dense_check(), (26, 1381188))
        rows = list(model.observe(True))
        self.assertEqual(len(rows), 52)
        self.assertEqual(rows[:3], list(model.observe(False)))
        self.assertEqual(rows[0], (1063773052897491358313679454236471, [199]*19))
        self.assertEqual(rows[3][0], 3256448121114689258627894357599432)
        self.assertEqual(rows[-2], (54784312224218839094799394096873042, [5]+[39]*18))
        self.assertEqual(rows[-1], (54806021878359603266699481585837872,
                                   [5, 5, 7, 7, 5, 5, 5, 39, 33, 5, 6, 39, 5]))
        self.assertEqual(sum(len(xs) for _, xs in rows), 982)

    def test_paired_select(self):
        import check_paired_focus as model
        hits = list(model.select_rows(True))
        self.assertEqual(len(hits), 50)
        self.assertEqual(hits[:-1], list(model.select_rows(False)))
        self.assertEqual(hits[0], "PairedSelect 29 hit 1 at 21709654140766116310118110658075.")
        self.assertEqual(hits[48], "PairedSelect 29 hit 49 at 1063773052897491321038783545476515.")
        self.assertEqual(hits[49], "PairedSelect 29 hit 50 at 54806021878359603003445529230220612.")
        positions = [int(row.split()[-1][:-1]) for row in hits]
        self.assertEqual(positions, sorted(set(positions)))

    def test_focus_receipts(self):
        import check_affine_focus as alu
        import check_paired_focus as model
        arith = list(alu.predictions())
        rows = list(model.predictions(True))
        hits = list(model.select_rows(True))
        check = driver["check_focus"]
        with patch.object(alu, "predictions", lambda: arith), \
                patch.object(model, "predictions", lambda full: rows if full else rows[:3]), \
                patch.object(model, "select_rows", lambda full: hits if full else hits[:49]):
            all_rows = arith + rows + hits
            check("\n".join(all_rows), full=True)
            check("\n".join(arith + rows[:3] + hits[:49]), full=False)
            # Swap the last two words, preserving even the entire histogram.
            changed = rows[-1].replace(",6,39,5.", ",6,5,39.")
            for bad in (arith[1:] + rows, arith + rows[:3], arith + rows[::-1],
                        arith + rows + rows[-1:], arith + rows[:-1] + [changed],
                        arith + [rows[0].replace("6471 words", "6472 words")] + rows[1:]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad + hits), full=True)
            for bad in (hits[:-1], hits + hits[:1], hits[::-1], hits[:20] + hits[21:],
                        hits[:-1] + [hits[-1].replace("0612.", "0613.")]):
                with self.assertRaises(ValueError):
                    check("\n".join(arith + rows + bad), full=True)
            with self.assertRaises(ValueError):
                check("\n".join(all_rows), full=False)

    def test_event_reference(self):
        import check_paired_events as model
        self.assertEqual(model.dense_check(), (977, 1381188))
        # These tests can be grouped only when the bodies have no hits.
        m = model.Events({"input": [(1, 5)]})
        test = (".take", "input", {True: (".jump", True), False: (".jump", True),
                                   None: (".jump", False)})
        m.run((".loop", test, (".step", (".put", "output", True, (".jump", None)))))
        self.assertEqual(m.log, [(i, 9) for i in (1, 3, 5, 7, 9)])
        self.assertEqual(m.clock, 11)
        with self.assertRaises(AssertionError):
            m.grouped({6: 99, 29: 1})

    def test_event_positions(self):
        import check_paired_events as model
        import check_paired_focus as focus
        xs = model.events(True)
        self.assertEqual(len(xs), 76949)
        self.assertEqual(xs[:5600], model.events(False))
        self.assertEqual(xs[0], (5, 9))
        self.assertEqual(xs[-1], (54806021878359603266699481585837867, 9))
        self.assertEqual(len(dict(xs)), len(xs))
        self.assertEqual([j for j, z in xs if z == 29],
                         [int(row.split()[-1][:-1]) for row in focus.select_rows(True)])
        by_position = dict(xs)
        for start, window in focus.observe(True):
            for i, z in enumerate(window):
                self.assertEqual(by_position.get(start+i), z if z in model.SELECTED else None)

    def test_event_coverage(self):
        import check_paired_events as model
        import check_paired_focus as focus
        for full, counts in [(False, (1097714, 1842, 1101472)), (True, (1098720, 1845, 1173824))]:
            self.assertEqual(model.coverage(full), counts)
            _, ranges, windows, spans = model.observation(full)
            expected = [(tick, tuple(words)) for tick, words in focus.observe(full)]
            self.assertEqual(list(windows), expected[:-1] if full else expected)
            # Recover the lengths from the printed runs, checking continuity
            # independently of the observer's running event count.
            chunks = iter(ranges)
            for start, n in (*spans[:2], *spans[2+len(windows):]):
                for k in range(0, n, 1024):
                    _, pos, words = next(chunks)[:-1].split()
                    self.assertEqual(int(pos), start+k)
                    size = sum(int(s.split("*")[1]) for s in words.split(","))
                    self.assertEqual(size, min(1024, n-k))
            self.assertIsNone(next(chunks, None))

    def test_event_receipts(self):
        import check_paired_events as model
        check = driver["check_events"]
        for full in (False, True):
            xs, ranges = model.trace(full)
            rows = list(model.event_rows(full))
            decoded = []
            for row in rows:
                _, index, words = row[:-1].split()
                self.assertEqual(int(index), len(decoded))
                pos = 0
                for pair in words.split(","):
                    delta, word = map(int, pair.split("/"))
                    self.assertGreater(delta, 0)
                    pos += delta
                    decoded.append((pos, word))
            self.assertEqual(tuple(decoded), xs)
            output = "\n".join([*ranges, *rows])
            check(output, full=full)
            # Moving the first event one place, or swapping two literal
            # instructions, preserves all counts and the total duration.
            self.assertIn("PairedEvents 0 5/9,1/9,", output)
            self.assertIn("PairedLiteral 0 6*1,5*4,", output)
            for bad in (output.replace(" 5/9,1/9,", " 4/9,2/9,", 1),
                        output.replace(" 6*1,5*4,", " 5*4,6*1,", 1),
                        output + "\n" + rows[-1], output.replace(ranges[17], ""),
                        output.replace(rows[41], rows[42])):
                with self.assertRaises(ValueError):
                    check(bad, full=full)
            with self.assertRaises(ValueError):
                check(output, full=not full)

    def test_column_index(self):
        from check_affine import expand, run
        from check_column_index import Columns
        positions = 0
        for w in range(1, 6):
            sign = 1 << (w-1)
            for div in (False, True):
                xs = range(2*sign) if div else range(-sign, sign)
                ys = range(1, 2*sign) if div else xs
                for x in xs:
                    for y in ys:
                        c = Columns(div, w, x, y)
                        words = expand(run(div, w, x, y, dense=True)[1])
                        self.assertEqual([c.word(j) for j in range(c.steps)], words)
                        self.assertIsNone(c.word(-1))
                        self.assertIsNone(c.word(c.steps))
                        positions += c.steps
        self.assertEqual(positions, 229808)

    def test_scan_replay(self):
        from check_affine import expand, row, seed
        from check_column_index import Columns
        from check_scan_replay import replay, row_start
        for div, x, y in [(False, -1, -877), (False, -3, 23), (False, 7, -581), (True, 17, 17)]:
            w = 41
            c = Columns(div, w, x, y)
            state = seed(x, y, w)
            words = []
            for i in range(w):
                if i < 32:
                    self.assertEqual(row_start(c, i), state)
                state, bands = row(div, state, dense=True)
                words.extend(expand([(1, bands)]))
            for i in range(32):
                for scan in range(4 if div else 2):
                    for col in [0, 7, w-9, w-8]:
                        pos = i*c.stride+1+scan*(w+1)+col
                        end = pos+w-col
                        self.assertEqual(replay(c, pos), (words[pos], words[end-8:end+9]))
                        if col <= 7:
                            self.assertEqual(replay(c, pos, radius=33), (words[pos], words[end-33:end+34]))
        with self.assertRaises(AssertionError):
            row_start(Columns(True, 20, 7, 5), 19)

    def test_index_boundaries(self):
        from check_paired_index import Index, dense_check
        self.assertEqual(dense_check(), 1381188)
        trace = Index()
        self.assertIsNone(trace.word(0))
        words = []
        for n, x, y in [(17, 7, 9), (18, 5, 0), (1, 29, 0), (16, 6, 8), (19, 6, 9)]:
            trace.repeat(n, x, y)
            words.extend(([x, y] if y else [x])*n)
            self.assertEqual([trace.word(j) for j in range(trace.steps)], words)
            self.assertIsNone(trace.word(-1))
            self.assertIsNone(trace.word(len(words)))

    def test_index_agrees_with_literal_observations(self):
        from check_paired_events import observation
        from check_paired_index import paired_index
        for full in (False, True):
            trace = paired_index(full)
            self.assertIsNone(trace.word(-1))
            self.assertIsNone(trace.word(trace.steps))
            self.assertEqual(trace.word(0), 6)
            if full:
                self.assertEqual(trace.word(trace.steps-1), 5)
            selected, lines, windows, _ = observation(full)
            self.assertTrue(all(trace.word(j) == z for j, z in selected))
            for _, start, runs in (line[:-1].split() for line in lines):
                j = int(start)
                for item in runs.split(","):
                    z, n = map(int, item.split("*"))
                    self.assertTrue(all(trace.word(i) == z for i in range(j, j+n)))
                    j += n
            for start, words in windows:
                self.assertEqual(tuple(trace.word(start+i) for i in range(len(words))), words)

    def test_scan_coverage(self):
        from check_paired_scans import observations, coverage
        self.assertEqual(observations(False), observations(True)[:600])
        self.assertEqual(sum(coverage(False).values()), 10800)
        counts = coverage(True)
        self.assertEqual(counts, {5: 10048, 6: 3800, 7: 1199, 28: 50, 793: 106117,
                                  819: 6788, 923: 40958, 949: 12804})
        self.assertEqual(sum(counts.values()), 181764)

    def test_boundary_coverage(self):
        from check_paired_scans import boundaries, boundary_coverage
        self.assertEqual(boundary_coverage(False), 4905600)
        self.assertEqual(boundary_coverage(True), 82561248)
        self.assertEqual(boundaries(False), boundaries(True)[:600])

    def test_union_of_issued_ranges(self):
        from check_issued_ranges import uncovered
        from itertools import product
        for n in range(6):
            ranges = [(a, b) for a in range(n+1) for b in range(a, n+1)]
            for xs in product(ranges, repeat=3):
                missing = list(uncovered(n, xs))
                self.assertTrue(all(b < c for (_, b), (c, _) in zip(missing, missing[1:])))
                self.assertEqual([k for a, b in missing for k in range(a, b)],
                                 [i for i in range(n) if not any(a <= i < b for a, b in xs)])
        for span in [(-1, 3), (4, 2), (4, 7)]:
            with self.assertRaises(AssertionError):
                list(uncovered(6, [span]))

    def test_issued_range_receipts(self):
        from check_issued_ranges import predictions, result
        check = driver["check_issued_ranges"]
        self.assertEqual(result(False)[1:5:2], (9182843, 7037))
        self.assertEqual(result(True)[1:5:2], (140540384, 113347))
        self.assertEqual(result(True)[4:], (1092163, result(True)[0]-95))
        for full in (False, True):
            data = "\n".join(predictions(full))
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for field in ("terms", "steps", "distinct", "missing"):
                with self.assertRaises(ValueError):
                    check(data.replace(f" {field} ", f" {field} 9", 1), full=full)

    def test_literal_gap_replay(self):
        from check_gap_replay import GapReplay, dense_check, LIMIT
        from check_width import primitive
        self.assertEqual(dense_check(), (256, 8320))
        for attempt in [lambda m: m.emit(5), lambda m: m.columns(False, 3, 1, 1),
                        lambda m: m.finish()]:
            with self.assertRaises(AssertionError):
                attempt(GapReplay({}, 0, [(0, 1)]))
        m = GapReplay({"pw": [(1, 1200)]}, 0, [(128, 128+LIMIT)])
        m.run(primitive("moveAll", "pw", "base"))
        self.assertEqual(m.finish(), ((128, (39,)*LIMIT),))
        self.assertEqual(m.clock, 1201)

    def test_gap_replay_residuals(self):
        from check_gap_replay import result, residual
        self.assertEqual(result(False), result(True)[:200])
        self.assertEqual(result(True)[0], (1092163, (5, 5)))
        for full, want in [(False, (434, 9183277, 6837, 407724930142686)),
                           (True, (105668, 140646052, 73036, 407724930100735))]:
            issued, total, _, gaps, first, _, least = residual(full)
            self.assertEqual((issued, total, gaps, least), want)
            self.assertEqual(first, 1092166)

    def test_gap_replay_receipts(self):
        from check_gap_replay import predictions
        check = driver["check_gap_replay"]
        for full in (False, True):
            rows = list(predictions(full))
            data = "\n".join(rows)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for bad in [rows[:-1], rows[1:], rows+rows[:1], rows[::-1],
                        [rows[1], rows[0], *rows[2:]], rows[:-1]+[rows[-2]]]:
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)
            for field in ("1092163 ", "5,5.", "distinct ", "missing ", "gaps ", "shortest "):
                with self.assertRaises(ValueError):
                    check(data.replace(field, field+"9", 1), full=full)

    @skipUnless(which("node"), "Node interpreter")
    def test_width_stream(self):
        from check_width_stream import run
        from check_width_route import route
        for m in (2, 3, 7, 16, 64, 256):
            path = route(m, 0)
            (start, a), (b, c), (d, stop) = run(path, m)
            self.assertEqual((start, stop), (0, path.ticks))
            self.assertEqual(b-a, (m*m-2*m)*(2*m+3))
            self.assertEqual(c-b, m*(2*m+3)+m*m+2)
            self.assertEqual(stop-d, m*m+3*m+6)

    @skipUnless(which("node"), "Node interpreter")
    def test_width_stream_rejects(self):
        from check_width_stream import schedule, SCRIPT
        from check_width_route import route
        for change in ("instruction", "restart", "exit"):
            data, _, _ = schedule(route(4, 0), 3)
            if change == "instruction":
                # Remove the only unconditional push.
                put, = (ins for ins in data["code"] if ins[0] == -1)
                put[1] = -1
            elif change == "restart":
                data["resume"][1][5] += 1
            else:
                end, = (ins for ins in data["code"] if ins[4] == -1)
                end[4] = data["entry"]
            proc = subprocess.run(["node", str(SCRIPT)], input=json.dumps(data),
                                  text=True, capture_output=True)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("word 1, expected 9" if change == "instruction" else "AssertionError",
                          proc.stderr)

    @skipUnless(which("node"), "Node interpreter")
    def test_width_prefix_dispatch(self):
        from check_width_stream import run, run_prefix, schedule, SCRIPT
        from check_width_route import route
        for m, rows in ((2, 2), (9, 40), (128, 2048), (512, 8192)):
            path = route(m, 0)
            self.assertEqual(run_prefix(path, rows), run(path, rows)[0])
        for change in ("alias", "jump", "word"):
            data, _, _ = schedule(route(8, 0), 13)
            data["prefixOnly"] = True
            # Remove the second push or break the inner cube loop.
            put, = (ins for ins in data["code"] if ins[:3] == [3, 8, 6])
            if change == "jump":
                put[3] = put[4]
            else:
                put[2] = put[0] if change == "alias" else -1
            proc = subprocess.run(["node", str(SCRIPT)], input=json.dumps(data),
                                  text=True, capture_output=True)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("word 39, expected 199" if change == "word" else "AssertionError",
                          proc.stderr)

    def test_width_stream_union(self):
        # Audit the placement of the three windows. This test does not
        # substitute for running the large individual dispatches.
        from check_width_ledger import prefix
        from check_width_route import route
        from check_width_stream import coverage, schedule
        _, offsets, _ = schedule(route(66283, 0), 66283)
        base = prefix()[0]
        windows = [(base+a, base+b) for a, b in offsets]
        self.assertEqual(windows, [(1092163, 17575830773),
                                   (582433430571360, 582446611078478),
                                   (10774800961130038, 10774805354764982)])
        self.assertEqual(coverage(False, windows),
                         (35131381569, 35158063946, 3256448121114689258627859199535486, 6838))
        self.assertEqual(coverage(True, windows),
                         (35131381569, 35289526721, 54806021878359603266699446296311164, 73037))

    def test_extended_width_union(self):
        from check_width_ledger import prefix
        from check_width_route import route
        from check_width_stream import extended_windows, coverage, schedule, PREFIX_ROWS
        path = route(66283, 0)
        base = prefix()[0]
        _, offsets, _ = schedule(path, PREFIX_ROWS)
        windows = extended_windows(path, base, offsets[0])
        self.assertEqual(windows[0], (1092163, 149381896178))
        self.assertEqual(windows[0][1]-17575830773, 131806065405)
        self.assertEqual(coverage(False, windows),
                         (166937446974, 166964129351, 3256448121114689258627727393470081, 6838))
        self.assertEqual(coverage(True, windows),
                         (166937446974, 167095592126, 54806021878359603266699314490245759, 73037))
        with self.assertRaises(AssertionError):
            extended_windows(path, base, (0, offsets[0][1]-1))

    @skipUnless(which("node"), "Node interpreter")
    def test_width_live_cuts(self):
        from check_width_stream import run_prefix, schedule, SCRIPT
        from check_width_route import route
        path = route(128, 0)
        self.assertEqual(run_prefix(path, 4096, [1, 128, 2048, 4095]),
                         schedule(path, 4096)[1][0])
        for cuts in ([0], [4096], [128, 1], [128, 128], [0.5]):
            data, _, _ = schedule(path, 4096)
            proc = subprocess.run(["node", str(SCRIPT)], text=True, capture_output=True,
                                  input=json.dumps(dict(data, prefixOnly=True, cuts=cuts)))
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("AssertionError", proc.stderr)

    def test_long_width_union(self):
        from check_width_route import route
        from check_width_stream import extended_windows, coverage, schedule, LONG_ROWS
        path = route(66283, 0)
        _, offsets, _ = schedule(path, LONG_ROWS)
        windows = extended_windows(path, 1092163, offsets[0], LONG_ROWS)
        self.assertEqual(windows[0], (1092163, 289975032610))
        self.assertEqual(windows[0][1]-149381896178, 140593136432)
        self.assertEqual(coverage(False, windows),
                         (307530583406, 307557265783, 3256448121114689258627586800333649, 6838))
        self.assertEqual(coverage(True, windows),
                         (307530583406, 307688728558, 54806021878359603266699173897109327, 73037))

    def test_cube_seams(self):
        from check_cube_rows import LONG_ROWS, M, STOP, request, route, union
        path = route(M, 0)
        _, whole, want = request(path, LONG_ROWS, STOP)
        mid = (LONG_ROWS+STOP)//2
        _, left, _ = request(path, LONG_ROWS, mid)
        _, right, _ = request(path, mid, STOP)
        self.assertEqual(whole, (left[0], right[1]))
        self.assertEqual(left[1], right[0])
        self.assertEqual(want[0], 582143455538750)
        self.assertEqual(union(False, path, [left, right])[:2], (want[0], 307557265783+want[0]))
        self.assertEqual(union(True, path, [whole])[3:], (73036, (582446611078478, 10774800961130038)))
        self.assertEqual(union(True, path, [left])[3], 73037)
        for bad in ([], [right], [left, left], [left, (right[0]+1, right[1])],
                    [left, (right[0], right[1]+1)]):
            with self.assertRaises(AssertionError):
                union(False, path, bad)

    @skipUnless(which("node") and os.environ.get("HASSE_CUBE_EXE"), "Node and cube executable")
    def test_cube_lanes(self):
        from check_cube_rows import request, route, run
        from check_width_stream import run_prefix
        exe = os.environ["HASSE_CUBE_EXE"]
        for m in (4, 17, 33, 64, 128):
            path = route(m, 0)
            end = m*m//2
            self.assertEqual(run(exe, path, 0, end)[1], run_prefix(path, end)[1])
            self.assertEqual(run(exe, path, end-1, m*m)[0], run(exe, path, 0, end-1)[1])
        path = route(32, 0)
        for bit in (0, 1, 63, 127, 128, 193, 255):
            message, _, _ = request(path, 0, 257, bit)
            result = subprocess.run([exe], input=message, text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("testc", result.stderr)
        message, _, _ = request(path, 42, 300)
        for line, field in [(1, 4), (2, 2), (3, 5), (4, 7)]:
            lines = message.splitlines()
            row = lines[line].split()
            row[field] = str(int(row[field])+1)
            lines[line] = " ".join(row)
            result = subprocess.run([exe], input=chr(10).join(lines), text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)

    def test_double_schedule(self):
        from check_double_steps import M, receipts, request, route, slices, union
        path = route(M, 0)
        cuts = list(slices(M))
        self.assertEqual(len(cuts), 350)
        spans, rows = [], []
        for j, cut in enumerate(cuts):
            _, (a, b), _ = request(path, *cut)
            rows.append(" ".join(map(str, ("Slice", j, *cut, "local", a, b, "issued", b-a))))
            spans.append((a, b))
        self.assertEqual(spans[0][0]+1092163, 582446611078478)
        self.assertEqual(spans[-1][1]+1092163, 10774800961130038)
        total = 10192354350051560
        self.assertEqual(sum(b-a for a, b in spans), total)
        for full, old, gaps in [(False, 582451012804533, 6837), (True, 582451144267308, 73036)]:
            complete = union(full, path, spans)
            self.assertEqual(complete[:2], (total, total+old))
            self.assertEqual(complete[3], gaps-1)
            partial = union(full, path, spans[:-1])
            self.assertEqual(partial[3:], (gaps, tuple(x+1092163 for x in spans[-1])))
        with TemporaryDirectory() as work:
            log = Path(work) / "pieces"
            log.write_text(chr(10).join(rows))
            self.assertEqual(receipts(path, [log], 350), spans)
            for broken in (rows[1:], rows[:-1], rows*2, rows[::-1],
                           [rows[0].replace("issued", "skipped"), *rows[1:]],
                           [rows[0][:-1]+"0", *rows[1:]]):
                log.write_text(chr(10).join(broken))
                with self.assertRaises(AssertionError):
                    receipts(path, [log], 350)

    @skipUnless(os.environ.get("HASSE_DOUBLE_EXE"), "doubling executable")
    def test_double_loops(self):
        from check_double_steps import request, route, run
        exe = os.environ["HASSE_DOUBLE_EXE"]
        for m in (2, 17, 26, 65):
            path = route(m, 0)
            for level in range(3):
                n = m**3 << level
                for loop in range(5):
                    a, b = run(exe, path, level, loop, 0, n+1)
                    self.assertEqual(run(exe, path, level, loop, 0, n), (a, b-1))
                    self.assertEqual(run(exe, path, level, loop, n, n+1), (b-1, b))
        path = route(33, 0)
        n = 33**3
        for bit in (0, 1, 127, 255, 256, 16383, 16384, 32767, 32768, n-1):
            message, _, _ = request(path, 0, 0, 0, n+1, bit)
            result = subprocess.run([exe], input=message, text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            # The checker reports the failed vector or tail-bit condition.
            self.assertIn("check_double_steps.c:", result.stderr)
            self.assertIn("bits" if bit == n-1 else "_mm256_testc_si256", result.stderr)
            self.assertFalse(result.stdout)
        message, _, _ = request(path, 1, 2, 342, 1003)
        for line, field in [(1, 0), (1, 1), (1, 3), (1, 4), (1, 5), (2, 0), (2, 7)]:
            data = message.splitlines()
            row = data[line].split()
            row[field] = str(int(row[field])+1)
            data[line] = " ".join(row)
            result = subprocess.run([exe], input=chr(10).join(data), text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)

    def test_column_fringes(self):
        from check_column_fringes import dense_check
        self.assertEqual(dense_check(), (972, 953382))

    def test_fringe_order(self):
        from check_column_index import Columns
        from check_fringe_order import _read, dense_check, fringes
        self.assertEqual(dense_check(), (972, 953382))
        # With a zero operand every accumulator stays zero. Changing
        # the order of two factor bits still changes the dispatches.
        c = Columns(False, 33, 45, 0)
        _, side = fringes(c, 13)
        _, *blocks = side.encode().split(";")
        prefix, digits = blocks[-1].rsplit(",", 1)
        self.assertNotEqual(digits, digits[::-1])
        with self.assertRaises(AssertionError):
            _read(c, 20, 31, [*blocks[:-1], prefix+","+digits[::-1]], side.hist)

    def test_order_words(self):
        from check_affine import expand, run
        from check_column_index import Columns
        from check_fringe_order import fringes
        from check_gap_order import periodic
        from check_middle_cycles import cycle
        from check_order_words import read, samples
        from check_tile_slices import encode
        for div, x, y in [(False, -13, 5), (False, -3, -5), (False, 0, -10),
                          (False, 97, 4), (True, 1, 1), (True, 71, 71)]:
            c = Columns(div, 33, x, y)
            words = expand(run(div, c.w, x, y, dense=True)[1])
            a, b = c.stride, (c.w-2)*c.stride
            left, right = fringes(c, 13)
            tile = encode([(7, cycle(c, 13))])
            body = f"M{left.encode()} T{tile} M{right.encode()}"
            self.assertEqual(read(body, b-a, range(b-a+1)), words[a:b]+[None])
            self.assertGreater(samples(body, a, b, c.word), 5)
            with self.assertRaises(AssertionError):
                read(body, b-a+1, [0])
        pieces = [(5, 0, 1), (6, 7, 10**34), (7, 0, 4)]
        _, r, body = periodic(pieces)
        self.assertEqual(read(body, r.steps, [0, 1, 2, r.steps-5, r.steps-1, r.steps]),
                         [5, 6, 7, 7, 7, None])
        with self.assertRaises(AssertionError):
            read("T2:6*1/-1,5*1/1", 4, [0])

    def test_gap_order(self):
        from collections import Counter
        from check_affine import W, counts
        from check_column_index import Columns
        from check_div_receipts import coordinates
        from check_gap_order import column
        from check_sample_order import coalesce, tiles
        from check_middle_cycles import cycle, MARGIN
        from check_order_words import samples
        from check_tile_slices import crop, runs
        from check_unit_packets import packets
        _, probe, _, start, *_ = coordinates(48)
        c = Columns(True, W, 1, 1)
        lo, hi = start+MARGIN*c.stride, start+(W-MARGIN)*c.stride
        stats = Counter()
        rows = list(column(start, c, probe-1, (start, lo, hi, cycle(c)), stats))
        self.assertEqual(len(rows), 21)
        self.assertEqual(stats["families"], 2)
        self.assertEqual(sum("M" in row[-1][-1] for row in rows), 2)
        for a, b, _, (hist, summary, body) in rows:
            parts = crop(packets(W), a-start, b-start)
            self.assertEqual((hist, summary), (counts(parts), runs(parts)))
            samples(body, a-start, b-start, c.word)
            self.assertEqual(coalesce(tiles(body, start, a, W)), coalesce(parts))
            if "M" in body:
                with self.assertRaises(AssertionError):
                    list(tiles(body.replace(f"M1,{W},1,", f"M1,{W},2,"), start, a, W))

    def test_order_tables(self):
        from collections import Counter
        from check_column_index import Columns
        from check_fringe_order import fringes
        from check_order_tables import check_run_ends, decode, interior
        from check_word_runs import literal
        from check_probe_replay import retained

        for div, x, y in [(False, -3, 5), (False, -7, -6), (False, 11, -9), (True, 13, 13)]:
            c = Columns(div, 33, x, y)
            for side in fringes(c, 13):
                self.assertEqual(decode("M"+side.encode()), (side.hist, side.runs))
        # A periodic pair joins a tile. Adjacent rows also join at 5.
        body = "P7,5,2 T3:5*4/-1,6*2/1,5*1/0 P5,0,7"
        words = [7, 5]*2
        for j in range(3):
            words.extend([5]*(4-j)+[6]*(2+j)+[5])
        words.extend([5]*7)
        self.assertEqual(decode(body), (Counter(words), literal(words)))
        # Identical histograms and run statistics need not mean equal words.
        a = "T1:793*2/0,923*1/0,793*3/0"
        b = "T1:793*3/0,923*1/0,793*2/0"
        self.assertEqual(decode(a), decode(b))
        self.assertNotEqual(interior(a), interior(b))
        check_run_ends(a, 6, interior(a))
        for bad in (interior(b), ((793, 1), (793, 1), (923, 1), (793, 3)), ((793, 5),)):
            with self.assertRaises(AssertionError):
                check_run_ends(a, 6, bad)
        for bad in (body, "T2:793*1/0", "T1:793*1/1,923*1/-1"):
            with self.assertRaises(AssertionError):
                interior(bad)
        hit = (2, 8, "sample-interior", b"2 8 sample-interior T1:793*6/0", 1)
        other = (10, 16, "product-interior", b"10 16 product-interior T1:793*6/0", 1)
        self.assertEqual(list(retained([hit, other], {(2, 8)})), [other])
        for targets in ({(3, 8)}, {(2, 7)}, {(10, 16)}):
            with self.assertRaises(AssertionError):
                list(retained([hit, other], targets))
        with self.assertRaises(AssertionError):
            list(retained([(*hit[:3], hit[3].replace(b"793", b"923"), 1)], {(2, 8)}))

    def test_sample_order(self):
        from check_sample_order import check, expected
        from check_tile_slices import encode
        lines = [f"{a} {b} {kind} T"+encode(parts).replace(" ", " T")
                 for a, b, kind, _, parts in expected()]
        self.assertEqual(check(lines), (980, 1063773052897430590447150189637911))
        selected = {tuple(map(int, line.split()[:2])) for line in lines if "sample-interior" in line}
        self.assertEqual(len(selected), 147)
        self.assertEqual(check((line for line in lines if "sample-interior" not in line), selected),
                         (833, 1063773052897430590447150189637911-231167117812337052))
        with self.assertRaises(AssertionError):
            check(lines[1:], {tuple(map(int, lines[0].split()[:2]))})
        with self.assertRaises(ValueError):
            check(lines[:-1])
        with self.assertRaises(AssertionError):
            check(reversed(lines))
        # Exchange failed reads inside a repeated row while retaining
        # counts, length and the two endpoints.
        j = next(i for i, line in enumerate(lines) if "28*1/0" in line and "5*1/0" in line)
        bad = lines[j].replace("28*1/0", "_", 1).replace("5*1/0", "28*1/0", 1).replace("_", "5*1/0")
        with self.assertRaises(AssertionError):
            check(lines[:j]+[bad]+lines[j+1:])

    def test_outside_gaps(self):
        from check_column_index import Columns
        from check_outside_gaps import GapCounts, Index, dense_check, indexed
        self.assertEqual(dense_check(), (20632, 216122))
        trace = Index()
        trace.repeat(100, 39, 8)
        trace.local(Columns(True, 33, 1, 1))
        self.assertEqual(indexed(trace, 1, 200), {39: 99, 8: 100})
        for a, b in [(199, 201), (200, trace.steps), (201, 202)]:
            with self.assertRaises(AssertionError):
                indexed(trace, a, b)
        with self.assertRaises(AssertionError):
            GapCounts(trace, 0, [(1, 200)]).repeat(100, 8, 39)

    def test_outside_order(self):
        from check_outside_order import dense_check
        self.assertEqual(dense_check(), (5496, 118670))

    def test_column_runs(self):
        from check_column_runs import dense_check
        self.assertEqual(dense_check(), (21768, 7543856))

    def test_tile_slices(self):
        from check_tile_slices import crop, dense_check
        self.assertEqual(dense_check(), (20307, 1028785))
        for tiles in [[(5, [(1, 1, 1)])], [(4, [(1, 3, -1), (2, 1, 1)])]]:
            with self.assertRaises(AssertionError):
                crop(tiles, 0, 1)

    def test_unit_slice_receipts(self):
        from check_unit_slices import predictions, records
        check = driver["check_unit_slices"]
        rows = list(predictions(False))
        self.assertEqual(len(rows), 1029)
        self.assertEqual(sum(r[1] == "between" for r in records(False)), 245)
        check("\n".join(rows), full=False)
        i = next(i for i, row in enumerate(rows) if "923*1/0,5*1/0,923*1/0" in row)
        # An internal swap leaves the two endpoint words, length and frequencies unchanged.
        swapped = rows[i].replace("923*1/0,5*1/0,923*1/0", "5*1/0,923*1/0,923*1/0", 1)
        for bad in (rows[1:], rows+[rows[0]], rows[::-1],
                    [rows[0].replace(" 2 ", " 49 ", 1), *rows[1:]],
                    rows[:i]+[swapped]+rows[i+1:],
                    rows[:i]+[rows[i].replace("/0", "/1", 1)]+rows[i+1:]):
            with self.assertRaises(ValueError):
                check("\n".join(bad), full=False)

    def test_gap_sample_receipts(self):
        from check_div_receipts import coordinates
        from check_unit_slices import packet_samples
        check = driver["check_gap_samples"]
        rows = list(packet_samples(False))
        self.assertEqual(len(rows), 980)
        excluded = {coordinates(k)[1:3] for k in range(49)}
        self.assertTrue(excluded.isdisjoint(tuple(map(int, row.split()[2:4])) for row in rows))
        check("\n".join(rows), full=False)
        for bad in (rows[1:], rows+[rows[0]], rows[::-1],
                    [rows[0].replace(" 2 ", " 49 ", 1), *rows[1:]],
                    [rows[0].replace(",793,", ",0,", 1), *rows[1:]]):
            with self.assertRaises(ValueError):
                check("\n".join(bad), full=False)

    def test_gap_run_receipts(self):
        from check_gap_runs import predictions, records
        check = driver["check_gap_runs"]
        rows = list(predictions(False))
        self.assertEqual(len(rows), 6836)
        self.assertEqual(sum(r.count == 1 for _, _, r in records(False)), 2427)
        check("\n".join(rows), full=False)
        i = next(i for i, (_, _, r) in enumerate(records(False)) if r.first != r.last)
        head, count, first, last = rows[i][:-1].rsplit(" ", 3)
        for bad in (rows[1:], rows+[rows[0]], rows[::-1],
                    rows[:i]+[f"{head} {int(count)+1} {first} {last}."]+rows[i+1:],
                    rows[:i]+[f"{head} {count} {last} {first}."]+rows[i+1:]):
            with self.assertRaises(ValueError):
                check("\n".join(bad), full=False)

    def test_frequency_receipts(self):
        from check_gap_frequencies import predictions, records
        check = driver["check_gap_frequencies"]
        rows = list(predictions(False))
        self.assertEqual(len(rows), 6836)
        self.assertEqual(sum(len(bins) == 1 for _, _, bins in records(False)), 2427)
        check("\n".join(rows), full=False)
        # Keep the interval length fixed but swap the frequencies of two words.
        i = next(i for i, (_, _, bins) in enumerate(records(False))
                 if len(bins) >= 2 and bins[0][1] != bins[1][1])
        head, counts = rows[i][:-1].rsplit(" ", 1)
        first, second, *rest = counts.split(",")
        a, x = first.split("*")
        b, y = second.split("*")
        changed = head+" "+",".join([a+"*"+y, b+"*"+x, *rest])+"."
        for bad in (rows[1:], rows+[rows[0]], rows[::-1],
                    [rows[0].replace(" 2 ", " 49 ", 1), *rows[1:]],
                    [rows[0].replace("10774942793723948", "10774942793723949"), *rows[1:]],
                    rows[:i]+[changed]+rows[i+1:]):
            with self.assertRaises(ValueError):
                check("\n".join(bad), full=False)

    def test_middle_cycles(self):
        from check_affine import expand, run
        from check_column_index import Columns
        from check_middle_cycles import cycle, validate

        # Seven rows starting with eight consumed factor bits.
        for x in range(-8, 8):
            for y in range(-8, 8):
                for div in (False, True):
                    if div and (x < 0 or y <= 0):
                        continue
                    c = Columns(div, 23, x, y)
                    bands = cycle(c, 8)
                    seq = expand([(7, bands)])
                    lo, hi = 8*c.stride, 15*c.stride
                    self.assertEqual(seq, [c.word(i) for i in range(lo, hi)])
                    _, raw = run(div, c.w, x, y, dense=True)
                    self.assertEqual(seq, expand(raw[8:15]))
                    self.assertTrue(all(d == 0 for _, _, d in bands) or x < 0)
        c = Columns(False, 23, -5, 3)
        bands = cycle(c, 8)
        self.assertEqual({d for _, _, d in bands}, {-1, 0, 1})
        for j, (z, a, d) in enumerate(bands):
            for change in ((z+1, a, d), (z, a+1, d), (z, a, d+1)):
                with self.assertRaises((AssertionError, ValueError)):
                    validate(c, 8, 7, bands[:j]+(change,)+bands[j+1:])

    def test_middle_fragments(self):
        from collections import Counter
        from itertools import groupby
        from check_affine import expand
        from check_column_index import Columns
        from check_middle_cycles import cycle
        from check_middle_gaps import fragment, prefix

        for div, x, y in [(False, -5, 3), (False, -5, -3), (False, 2, -1), (True, 5, 6)]:
            c = Columns(div, 23, x, y)
            bands = cycle(c, 8)
            seen = Counter()
            seq = expand([(7, bands)])
            for i, z in enumerate(seq):
                self.assertEqual(prefix(bands, c.stride, 7, i), seen)
                seen[z] += 1
                for j in {i+1, (i//c.stride+1)*c.stride}:
                    runs = tuple((v, len(list(g))) for v, g in groupby(seq[i:j]))
                    self.assertEqual(fragment(bands, c.stride, i, j), runs)
            self.assertEqual(prefix(bands, c.stride, 7, len(seq)), seen)
            with self.assertRaises(AssertionError):
                prefix(bands, c.stride, 7, len(seq)+1)
            with self.assertRaises(AssertionError):
                fragment(bands, c.stride, c.stride-1, c.stride+1)

    def test_middle_slices(self):
        from check_affine import expand
        from check_column_index import Columns
        from check_middle_cycles import cycle
        from check_middle_slices import verify_parts
        from check_tile_slices import crop, runs
        from check_unit_packets import packets
        for div, x, y in [(False, -5, 3), (False, -5, -3), (False, 2, -1), (True, 1, 1)]:
            c = Columns(div, 23, x, y)
            rows = [(7, cycle(c, 8))]
            words = expand(rows)
            base = 8*c.stride
            for a in [0, 1, 4, c.stride-1, c.stride]:
                for b in [a+1, a+c.stride, len(words)-1, len(words)]:
                    parts = crop(rows, a, b)
                    verify_parts(c, base+a, base+b, parts)
                    self.assertEqual(expand(parts), words[a:b])
                    if div:
                        self.assertEqual(parts, crop(packets(c.w), base+a, base+b))
        # Exchange the two failed forward reads. This leaves the
        # frequencies, endpoints and number of runs unchanged.
        parts = crop(rows, 0, c.stride)
        n, row = parts[0]
        bad = list(row)
        bad[3], bad[9] = bad[9], bad[3]
        self.assertNotEqual(bad, list(row))
        self.assertEqual(runs(parts), runs([(n, bad)]))
        self.assertCountEqual(expand(parts), expand([(n, bad)]))
        with self.assertRaises(AssertionError):
            verify_parts(c, base, base+c.stride, [(n, bad)])

    def test_middle_samples(self):
        from check_affine import W
        from check_div_receipts import coordinates
        from check_middle_cycles import MARGIN, records
        from check_middle_gaps import prefix
        from check_scan_interiors import records as interiors

        stride = 4*W+5
        n = W-2*MARGIN
        scans = interiors(False)
        size = selected = 0
        for k, (start, lo, hi, bs) in enumerate(records(False)[:49]):
            first = (start+W*W-1-(W*W//3+W//5))//(W*W)
            self.assertEqual(first, 4*k)
            self.assertEqual((lo, hi), (start+MARGIN*stride, start+(W-MARGIN)*stride))
            for p in range(first, first+4):
                a, b, runs = scans[p]
                self.assertTrue(lo <= a < b <= hi)
                hits = prefix(bs, stride, n, b-lo)-prefix(bs, stride, n, a-lo)
                self.assertEqual(hits, {793: b-a})
                self.assertEqual(runs, ((793, b-a),))
                size += b-a
                if p == first and k < 16:
                    self.assertEqual(coordinates(k)[1:4], (a, b, start))
                    selected += b-a
        self.assertEqual((size, selected), (251145639389494206, 6523598882305812))

    def test_middle_receipts(self):
        from check_middle_cycles import predictions

        lines = list(predictions(False))
        check = driver["check_middle_cycles"]
        check(chr(10).join(lines), full=False)
        j = next(i for i, line in enumerate(lines) if "/-1" in line)
        for bad in (lines[:-1], lines[::-1], lines+[lines[0]],
                    [lines[0].replace("793*", "794*", 1), *lines[1:]],
                    lines[:j]+[lines[j].replace("/-1", "/1", 1)]+lines[j+1:]):
            with self.assertRaises(ValueError):
                check(chr(10).join(bad), full=False)

    def test_unit_packets(self):
        from check_affine import expand, run
        from check_column_index import Columns
        from check_guided import guided
        from check_unit_packets import verify

        for w in (*range(4, 34), 49, 128):
            c = Columns(True, w, 1, 1)
            xs = verify(c)
            _, raw = run(True, w, 1, 1, dense=True)
            self.assertEqual(expand(xs), expand(raw))
            for i in range(5):
                n, row = xs[i]
                self.assertIsNone(guided(True, w, 1, 1, xs[:i]+[(n+1, row)]+xs[i+1:]))
                for j, (z, a, d) in enumerate(row):
                    altered = row[:j]+[(z+1, a, d)]+row[j+1:]
                    self.assertIsNone(guided(True, w, 1, 1, xs[:i]+[(n, altered)]+xs[i+1:]))

    def test_unit_cuts(self):
        from collections import Counter
        from check_affine import expand
        from check_column_index import Columns
        from check_gap_partition import cuts, prefix
        from check_issued_ranges import arithmetic, uncovered
        from check_paired_scans import LOOKAHEAD, RADIUS
        from check_unit_packets import packets

        for w in (4, 8, 16):
            items = packets(w)
            seen = Counter()
            for i, z in enumerate(expand(items)):
                self.assertEqual(prefix(items, i), seen)
                seen[z] += 1
            self.assertEqual(prefix(items, i+1), seen)
            with self.assertRaises(AssertionError):
                prefix(items, i+2)

        from check_affine import W
        for div in (False, True):
            c = Columns(div, W, 1, 1)
            first = W*W//3+W//5
            old = list(arithmetic(0, div, 1024, False))
            for i in range(4 if div else 2):
                p = first+i*W*W
                fail = p+W-((p%c.stride-1)%(W+1))
                old.extend([(p-LOOKAHEAD, p+1), (fail-RADIUS, fail+RADIUS+1)])
            for i in (2, 1):
                old.extend(arithmetic((W-i)*c.stride, div, 5, i == 1))
            self.assertEqual(sorted((a, b) for _, a, b in cuts(0, c, first)),
                             list(uncovered(c.steps, old)))

    def test_unit_receipts(self):
        from check_unit_packets import predictions

        lines = list(predictions(False))
        check = driver["check_unit_packets"]
        check("\n".join(lines), full=False)
        for bad in (lines[:-1], lines[::-1], [lines[0].replace("29*1", "28*1"), *lines[1:]],
                    [lines[0].replace("923*1", "923*2", 1), *lines[1:]]):
            with self.assertRaises(ValueError):
                check("\n".join(bad), full=False)

    def test_interior_digits(self):
        from itertools import groupby
        from check_affine import row, seed
        from check_column_index import Columns
        from check_scan_interiors import arithmetic, replay
        count = 0
        for w in (5, 9, 33):
            for div, x, y in [(False, x, y) for x in (-7, -1, 0, 5) for y in (-6, -1, 0, 7)] + [
                    (True, 1, 1), (True, 13, 7), (True, 9, 2)]:
                c = Columns(div, w, x, y)
                state = seed(x, y, w)
                for i in range(w):
                    state, dense = row(div, state, dense=True)
                    self.assertEqual(len(dense), c.stride)
                    for scan in range(4 if div else 2):
                        base = 1+scan*(w+1)
                        for a, b in ((0, w), (1, w-1), (w//2, w//2+1)):
                            digits = [z for z, n, _ in dense[base+a:base+b]]
                            want = tuple((z, len(list(g))) for z, g in groupby(digits))
                            self.assertEqual(arithmetic(c, i, scan, a, b), want)
                            if x >> (w-i) in ((0,) if div else (0, -1)):
                                self.assertEqual(replay(c, i, scan, a, b), want)
                            count += len(digits)
        self.assertEqual(count, 44*sum(w*(2*w-1) for w in (5, 9, 33)))

    def test_interior_receipts(self):
        from check_scan_interiors import predictions, records
        check = driver["check_interiors"]
        rows = list(predictions(False))
        self.assertEqual(len(rows), 600)
        self.assertEqual(sum(b-a for a, b, _ in records(False)), 729596885063165445)
        check("\n".join(rows), full=False)
        index = next(i for i, row in enumerate(rows) if "," in row)
        head, runs = rows[index][:-1].rsplit(" ", 1)
        parts = runs.split(",")
        parts[0], parts[1] = parts[1], parts[0]
        reordered = [*rows[:index], head+" "+",".join(parts)+".", *rows[index+1:]]
        for bad in (rows[1:], rows+rows[:1], rows[::-1], reordered,
                    [rows[0].replace("793*", "794*"), *rows[1:]]):
            with self.assertRaises(ValueError):
                check("\n".join(bad), full=False)

    def test_live_div_gaps(self):
        from check_div_receipts import predictions
        check = driver["check_div_gaps"]
        rows = list(predictions())
        check("\n".join(rows))
        for broken in (rows[:-1], rows[::-1], rows + rows[:1],
                       [rows[0].replace("793.", "794."), *rows[1:]]):
            with self.assertRaises(ValueError):
                check("\n".join(broken))

    def test_final_order(self):
        from collections import Counter
        from check_final_order import verify, zero_row
        from check_final_probes import BITS, ENTRY, FINAL, VALUE, W

        a = ENTRY+FINAL.stride
        b = a+3*FINAL.stride
        body = "T3:"+",".join(f"{z}*{n}/0" for z, n in zero_row())
        masks = f"M1,{W},{VALUE:x},1;3,0,0,0"
        for text in (body, masks):
            verify(a, b, "between", text, Counter())
        # Swap the failed reads of comparison and rewind in every copy.
        bad = body.replace("28*1/0", "_", 1).replace(",5*1/0", ",28*1/0", 1).replace("_", "5*1/0")
        self.assertNotEqual(bad, body)
        for text in (bad, masks.replace(",1;", ",2;"), masks.replace(",0,0,0", ",0,1,0"),
                     masks.replace(f"{VALUE:x}", f"{VALUE+1:x}"), body.replace("T3:", "T2:")):
            with self.assertRaises(AssertionError):
                verify(a, b, "between", text, Counter())
        # A row can repeat up to the first set bit, never across it.
        stop = ENTRY+(W-BITS)*FINAL.stride
        verify(stop-3*FINAL.stride, stop, "between", body, Counter())
        with self.assertRaises(AssertionError):
            verify(stop-2*FINAL.stride, stop+FINAL.stride, "between", body, Counter())
        for col, word in ((BITS-1, 793), (BITS, 923)):
            with self.assertRaises(AssertionError):
                verify(ENTRY+1+col, ENTRY+2+col, "padding", f"P{word},0,1", Counter())

    def test_final_probes(self):
        from check_div_gaps import record
        from check_final_probes import ENTRY, FINAL, PARTS, probe, requests, suffix
        from check_final_receipts import validate
        from check_scan_interiors import arithmetic, replay
        from check_affine import W
        from check_paired_scans import RADIUS

        # Simulate receipts only. Test the kernels separately with test_div_bits.
        lines = []
        expected = {}
        for k in range(4):
            r = probe(k)
            self.assertEqual(r.base, ENTRY+r.row*FINAL.stride+1+r.scan*(W+1))
            self.assertEqual(r.cut(0), r.left)
            self.assertEqual(r.cut(PARTS), r.split)
            self.assertEqual(r.right-r.split, 4319*(k % 2))
            for key, data, want in requests(r):
                p, j, a, b = key
                src = 3 if r.scan % 2 else 1
                self.assertEqual(tuple(map(int, data.split())),
                                 (b-a, r.scan, src, src+1, 4-src, 5-src, 793, *r.shape(a), -1, -1))
                lines.append(record(key, want))
            words = suffix(r)
            self.assertEqual(words.count(923), 2168*(k % 2))
            lines.append(" ".join(map(str, ("Suffix", r.p, r.split, r.right, *words))))
            args = FINAL, r.row, r.scan, r.left-r.base, W-RADIUS
            expected[r.left, r.right] = arithmetic(*args)
            self.assertEqual(expected[r.left, r.right], replay(*args))
            spans, removed, counts = validate(lines, k+1)
            self.assertEqual(removed, expected)
            self.assertEqual(len(spans), PARTS*(k+1)+(k+1)//2)
            self.assertEqual(counts[-1], ((k+1)//2)*4319)

        # Reject even a permutation preserving the counts of both words.
        changed = lines[-1].replace("793 923", "923 793", 1)
        self.assertNotEqual(changed, lines[-1])
        for bad in (lines[1:], lines[::-1], lines+lines[:1], lines[:-1],
                    [lines[0].replace(" 793 ", " 923 "), *lines[1:]],
                    [*lines[:PARTS], *lines[PARTS+1:]], [*lines[:-1], changed]):
            with self.assertRaises(AssertionError):
                validate(bad, 4)

    def test_final_reconciliation(self):
        from collections import Counter
        from types import SimpleNamespace
        from check_div_gaps import record
        from check_final_probes import ENTRY, FINAL, PARTS, probe, suffix
        from check_final_receipts import reconcile
        from check_gap_order import column
        from check_middle_cycles import MARGIN, cycle

        # Regenerate the 21 actual gaps and supply simulated receipts for a
        # forward scan and a rewind. The last run count is not the gap count.
        lo = ENTRY+MARGIN*FINAL.stride
        hi = ENTRY+(FINAL.w-MARGIN)*FINAL.stride
        family = (ENTRY, lo, hi, cycle(FINAL))
        rows = []
        for a, b, tag, (_, summary, body) in column(ENTRY, FINAL, probe(0).left-1, family, Counter()):
            line = f"{a} {b} final-{tag} {body}\n".encode("ascii")
            rows.append((a, b, "final-"+tag, line, summary.count))
        trace = SimpleNamespace(column_passes=lambda: [(ENTRY, FINAL)])
        lines = []
        for k in range(2):
            r = probe(k)
            for j in range(PARTS):
                a, b = r.cut(j), r.cut(j+1)
                lines.append(record((r.p, j, a, b), (b-a, r.scan, 793, *r.shape(b))))
            lines.append(" ".join(map(str, ("Suffix", r.p, r.split, r.right, *suffix(r)))))
        with redirect_stdout(StringIO()):
            kept, spans, removed, counts = reconcile(trace, rows, lines, 2)
        self.assertEqual(removed, {(probe(k).left, probe(k).right) for k in range(2)})
        self.assertEqual(kept, [row for row in rows if row[:2] not in removed])
        self.assertEqual(len(kept), 19)
        self.assertEqual(sum(b-a for a, b in spans), 1397870108775843)
        self.assertEqual(counts[-1], 4319)

    def test_final_cuts(self):
        from check_final_probes import batches, predictions, tails
        check = driver["check_final_probes"]
        lines = [*predictions(True), *batches(True), *tails(True)]
        self.assertEqual(len(lines), 237)
        self.assertIn(" 2 1397870108775843 19 ", lines[230])
        check("", full=False)
        check("\n".join(lines), full=True)
        with self.assertRaises(ValueError):
            check("\n".join(lines), full=False)
        for bad in (lines[1:], lines[:-1], lines+lines[:1], lines[::-1],
                    [*lines[:-1], lines[-1].replace("793,923", "923,793", 1)]):
            with self.assertRaises(ValueError):
                check("\n".join(bad), full=True)

    def test_native_prefix(self):
        from check_div_gaps import after_prefix, record
        # Synthetic requests and rows test only the restart boundary.
        items = [((25, i, 3*i, 3*i+3), "request", (3, 2, 793, i)) for i in range(3)]
        rows = [(record(key, value)+"\n").encode("ascii") for key, _, value in items]
        with TemporaryDirectory() as tmp:
            saved = Path(tmp) / "prefix"
            for n in range(1, 4):
                saved.write_bytes(b"".join(rows[:n]))
                self.assertEqual(after_prefix(items, saved), items[n:])
            for invalid in (b"", rows[0][:-1], rows[0]+rows[0], rows[1], rows[0]+rows[2],
                            rows[0].replace(b"793", b"794"), b"".join(rows)+rows[0]):
                saved.write_bytes(invalid)
                with self.assertRaises(ValueError):
                    after_prefix(items, saved)

    def test_probe_batches(self):
        from check_probe_slices import batches
        check = driver["check_probe_batches"]
        for full in (False, True):
            lines = list(batches(full))
            check("\n".join(lines), full=full)
            self.assertIn(" 3 4717696281874296 977 ", lines[3])
            self.assertIn(" 4 5707841460591566 976 ", lines[4])
            self.assertIn(" 147 231167117812337052 833 ", lines[-1])
            for bad in (lines[1:], lines[::-1], lines+lines[:1],
                        [*lines[:3], lines[3].replace(" 977 ", " 978 "), *lines[4:]]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)

    def test_probe_resume(self):
        from check_probe_slices import restarts
        check = driver["check_probe_resume"]
        for full in (False, True):
            lines = list(restarts(full))
            check("\n".join(lines), full=full)
            self.assertIn(" 4 6 1572565427291643 1572565427291643 975 ", lines[0])
            self.assertIn(" 5 7 2154985675866016 3727551103157659 974 ", lines[1])
            self.assertIn(" 225459276351745486 833 ", lines[-1])
            for bad in (lines[1:], lines+[lines[0]], [lines[1], lines[0], *lines[2:]],
                        [lines[0], *lines[:1], *lines[2:]],
                        [lines[0].replace(" 975 ", " 976 "), *lines[1:]],
                        [*lines[:-1], lines[-1].replace(" 195 ", " 194 ")]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)

    def test_resume_logs(self):
        # Synthetic records exercise validation only. No native work is credited.
        from check_div_gaps import record, slices
        from check_probe_resume import batch, dispatch, retain
        plan = [dispatch(p) for p in (6, 7)]
        logs = [record(key, want) for key, _, want in slices(plan, 56)]
        selected, (pages, vectors, bits) = batch(logs, 6)
        self.assertEqual(selected, [(a, b) for _, a, b, *_ in plan])
        self.assertEqual(8192*pages+256*vectors+bits, 3727551103157659)
        for broken in (logs[1:], logs[:-1], logs+logs[:1], logs[56:]+logs[:56],
                       [*logs[:55], logs[55].replace(" 793 ", " 923 "), *logs[56:]],
                       [*logs[:-1], logs[-1]+"1"]):
            with self.assertRaises(AssertionError):
                batch(broken, 6)
        for bad_end in (4, 148):
            with self.assertRaises(AssertionError):
                batch(logs, bad_end)
        left, right = [f"{a} {b} sample-interior T1:793*{b-a}/0\n".encode() for a, b in selected]
        other = b"1 5 outside P7,0,4\n"
        self.assertEqual(retain([other, left, right], selected), [other])
        self.assertEqual(retain([left, other, right], selected[:1]), [other, right])
        for broken in ([right, left], [left], [left, left], [left, right.replace(b"793", b"923")],
                       [left.replace(b"sample-", b"final-"), right]):
            with self.assertRaises(AssertionError):
                retain(broken, selected)

    def test_probe_advance(self):
        from check_probe_resume import advances
        check = driver["check_probe_advance"]
        for full in (False, True):
            lines = list(advances(full))
            check("\n".join(lines), full=full)
            self.assertTrue(lines[0].endswith(" 990145178717477 41179002121433421 6780."))
            self.assertTrue(lines[2].endswith(" 4717696281875550 44906553224591494 6778."))
            if full:
                self.assertTrue(lines[5].endswith(" 4717696281875550 50031974567903446 72973."))
            for field in range(1, 7):
                changed = lines[0].rstrip(".").split()
                changed[field] = str(int(changed[field])+1)
                with self.assertRaises(ValueError):
                    check("\n".join([" ".join(changed)+".", *lines[1:]]), full=full)
            for bad in (lines[1:], lines+[lines[-1]], lines[::-1]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)

    def test_gap_borders(self):
        from itertools import product
        from check_probe_replay import bracketed
        # Enumerate raw windows, including overlaps, ties and empty cuts.
        # The oracle uses only a five-bit occupancy mask.
        intervals = [(a, b) for a in range(6) for b in range(a, 6)]
        for spans in product(intervals, repeat=2):
            seen = {i for x, y in spans for i in range(x, y)}
            expected = []
            for a, b in intervals:
                whole = (a < b and (a == 0 or a-1 in seen) and
                         (b == 5 or b in seen) and seen.isdisjoint(range(a, b)))
                self.assertEqual(bracketed(5, spans, [(a, b)]), whole)
                if whole:
                    expected.append((a, b))
            self.assertTrue(bracketed(5, spans, expected))
            if expected:
                self.assertFalse(bracketed(5, spans, expected*2))
            if len(expected) > 1:
                self.assertFalse(bracketed(5, spans, expected[::-1]))
        for invalid in [(-1, 0), (2, 1), (0, 6)]:
            self.assertFalse(bracketed(5, [], [invalid]))
            with self.assertRaises(AssertionError):
                bracketed(5, [invalid], [])

    def test_probe_progression(self):
        from check_probe_resume import LATER, address, price, W
        self.assertEqual(price(0), 0)
        for j, p in enumerate(LATER):
            a, b, *_ = address(p)
            self.assertEqual(price(j+1)-price(j), b-a)
            if j % 3:
                lo, hi, *_ = address(p-1)
                self.assertEqual(b-a-(hi-lo), W//4-1)
        self.assertEqual(price(147), 231167117812337052)
        for bad in (-1, 148):
            with self.assertRaises(AssertionError):
                price(bad)

    def test_next_probe_phase(self):
        from check_probe_resume import LATER, next_job
        for job, probe, sample, phase, length in (
                (43, 58, 14, "first rewind", 1572565427293980),
                (44, 59, 14, "comparison", 2154985675868353),
                (45, 61, 15, "second rewind", 990145178719755),
                (66, 89, 22, "subtraction", 990145178720667),
                (67, 90, 22, "first rewind", 1572565427295040),
                (68, 91, 22, "comparison", 2154985675869413),
                (69, 93, 23, "second rewind", 990145178720779),
                (70, 94, 23, "subtraction", 1572565427295152),
                (71, 95, 23, "first rewind", 2154985675869525),
                (72, 97, 24, "subtraction", 990145178720887),
                (73, 98, 24, "first rewind", 1572565427295260),
                (74, 99, 24, "comparison", 2154985675869633),
                (75, 101, 25, "second rewind", 990145178720990),
                (76, 102, 25, "subtraction", 1572565427295363),
                (77, 103, 25, "first rewind", 2154985675869736),
                (78, 105, 26, "subtraction", 990145178721089),
                (79, 106, 26, "first rewind", 1572565427295462),
                (80, 107, 26, "comparison", 2154985675869835),
                (81, 109, 27, "second rewind", 990145178721183),
                (82, 110, 27, "subtraction", 1572565427295556),
                (83, 111, 27, "first rewind", 2154985675869929),
                (84, 113, 28, "subtraction", 990145178721273),
                (85, 114, 28, "first rewind", 1572565427295646),
                (86, 115, 28, "comparison", 2154985675870019),
                (87, 117, 29, "second rewind", 990145178721358),
                (88, 118, 29, "subtraction", 1572565427295731),
                (89, 119, 29, "first rewind", 2154985675870104),
                (90, 121, 30, "subtraction", 990145178721439),
                (91, 122, 30, "first rewind", 1572565427295812),
                (92, 123, 30, "comparison", 2154985675870185),
                (93, 125, 31, "second rewind", 990145178721515),
                (94, 126, 31, "subtraction", 1572565427295888),
                (95, 127, 31, "first rewind", 2154985675870261),
                (96, 129, 32, "subtraction", 990145178721587),
                (97, 130, 32, "first rewind", 1572565427295960),
                (98, 131, 32, "comparison", 2154985675870333),
                (99, 133, 33, "second rewind", 990145178721654),
                (100, 134, 33, "subtraction", 1572565427296027),
                (101, 135, 33, "first rewind", 2154985675870400),
                (102, 137, 34, "subtraction", 990145178721717),
                (103, 138, 34, "first rewind", 1572565427296090),
                (104, 139, 34, "comparison", 2154985675870463),
                (105, 141, 35, "second rewind", 990145178721775),
                (106, 142, 35, "subtraction", 1572565427296148),
                (107, 143, 35, "first rewind", 2154985675870521),
                (108, 145, 36, "subtraction", 990145178721829)):
            self.assertEqual(next_job(job),
                             f"Next job {job}, probe {probe}, sample {sample}, {phase}, {length} positions.")
        self.assertEqual(next_job(len(LATER)), "All later sample probes complete.")

    def test_sample_two_restart(self):
        from check_div_gaps import record, slices
        from check_probe_resume import BASES, batch, dispatch, LATER
        # Check the two published count deltas independently of the logs.
        prior = sum(b-a for _, a, b, *_ in map(dispatch, LATER[4:6]))
        for (old, n, _), (new, m, _) in zip(BASES[4], BASES[6], strict=True):
            self.assertEqual((old-new, m-n), (2, prior))
        plan = [dispatch(p) for p in (9, 10, 11)]
        logs = [record(key, want) for key, _, want in slices(plan, 56)]
        for count in (1, 2, 3):
            spans, lanes = batch(logs[:56*count], 6+count, first=6)
            self.assertEqual(spans, [(a, b) for _, a, b, *_ in plan[:count]])
            self.assertEqual(sum(b-a for a, b in spans), 8192*lanes[0]+256*lanes[1]+lanes[2])
        # Resume at probe 11 without resubmitting either completed job.
        for (old, n, _), (new, m, _) in zip(BASES[6], BASES[8], strict=True):
            self.assertEqual((old-new, m-n), (2, sum(b-a for _, a, b, *_ in plan[:2])))
        last, lanes = batch(logs[112:], 9, first=8)
        self.assertEqual(last, spans[-1:])
        self.assertEqual(8192*lanes[0]+256*lanes[1]+lanes[2], 2154985675866223)
        for broken in (logs, logs[56:112], logs[113:], logs[112:]+logs[-1:]):
            with self.assertRaises(AssertionError):
                batch(broken, 9, first=8)
        for start, end in ((4, 7), (5, 8), (6, 6), (6, 8)):
            with self.assertRaises(AssertionError):
                batch(logs, end, first=start)
        with self.assertRaises(AssertionError):
            batch(logs[56:], 8, first=6)

    def test_published_probe_counts(self):
        from check_probe_resume import BASES, LATER, address
        # Check all published checkpoints against the independent clock cuts.
        for first, base in BASES.items():
            added = sum(b-a for a, b, *_ in map(address, LATER[4:first]))
            for (n, old, _), (left, count, digest) in zip(BASES[4], base, strict=True):
                self.assertEqual((n-left, count-old), (first-4, added))
                self.assertRegex(digest, r"^[0-9a-f]{64}$")

    def test_live_dispatch(self):
        from check_affine import START, W, seed
        from check_affine_focus import seek
        from check_live_dispatch import check_file, follow
        from check_probe_lean import predictions
        from check_probe_slices import address, cuts
        from itertools import islice
        a, _, start, _, phase = address(15)
        registers = seed(1, 1, W)
        rows = []
        end, returned = follow(3, start, registers, rows)
        self.assertEqual(end, start + W*(4*W+5)+1)
        self.assertEqual(returned, ((), registers[1], registers[2], (), (), registers[1]))
        self.assertEqual(rows, list(islice(predictions(), 600, 800)))
        pc, tapes, spare = seek(True, START, registers, a-start)
        self.assertEqual(spare, 0)
        _, fields = next(cuts(15, 56))
        check_file(pc, tapes, phase, fields)
        for bad in (start-1, start+1):
            with self.assertRaises(AssertionError):
                follow(3, bad, registers, [])
        for k in (0, 3):
            # Keep the height and leading zeros, corrupt the buried bit.
            damaged = tapes[k][:-1] + ((0, 1, 0),)
            with self.assertRaises(AssertionError):
                check_file(pc, tapes[:k]+(damaged,)+tapes[k+1:], phase, fields)
        with self.assertRaises(AssertionError):
            check_file(START, tapes, phase, fields)

    def test_probe_lean(self):
        import check_probe_lean as lean
        files, owners, requests = lean.scope()
        self.assertEqual({path.stem for path in files}, owners)
        self.assertIn("HasseProbeTransfer", owners)
        self.assertIn("HasseGapWindowTest", owners)
        self.assertIn("HasseDivisionProbes", owners)
        self.assertIn("HasseDispatchRows", owners)
        self.assertIn("HasseDispatchLog", owners)
        self.assertIn("HasseDispatchRun", owners)
        self.assertIn("HasseDispatchBatch", owners)
        self.assertIn("HasseDispatchGrid", owners)
        self.assertIn("HasseDispatchLocal", owners)
        for stage in ["Placement", "Ends", "Filter", "Reconstruct", "Halt", "Later", "Zero", "Restore"]:
            self.assertIn("HasseDispatch"+stage, owners)
        for proof in ["grid_exit", "records_ready", "finish_table", "empty_trace", "budget",
                      "continuous", "single_steps", "resume"]:
            self.assertIn(lean.DIV+"Dispatch.Sweep."+proof, requests)
        self.assertIn(lean.DIV+"Dispatch.later_counts", requests)
        self.assertIn(lean.DIV+"Dispatch.sample_eight", requests)
        for proof in ["native_start", "at_test", "at_push", "consecutive"]:
            self.assertIn(lean.DIV+"Dispatch.Sweep.Zero."+proof, requests)
        for proof in ["cuts", "at_right", "restore_words", "pair_words", "boundaries"]:
            self.assertIn(lean.DIV+"Dispatch.Sweep.Restore."+proof, requests)
        self.assertIn(lean.DIV+"Dispatch.Sweep.local_position", requests)
        self.assertIn(lean.DIV+"Dispatch.Sweep.delivered", requests)
        self.assertIn(lean.DIV+"Dispatch.Sweep.through_halt", requests)
        self.assertIn(lean.DIV+"Dispatch.counts", requests)
        self.assertIn(lean.DIV+"Dispatch.Caller.live_run", requests)
        self.assertIn(lean.DIV+"Dispatch.Caller.continuous", requests)
        code = lean.driver(owners, requests)
        self.assertEqual(re.findall(r"^#print axioms (\S+)", code, re.M), requests)
        rows = list(lean.predictions())
        self.assertEqual(len(rows), 9800)
        # Synthetic log input for the parser only.
        with patch.dict(lean.DRIVER, check_audit=lambda *_: None), redirect_stdout(StringIO()):
            clocks = list(lean.sample_clocks())
            self.assertEqual(len(clocks), 49)
            lean.check("\n".join(clocks+rows), owners, requests)
            for bad in (clocks[1:], clocks[::-1], clocks+clocks[-1:], [clocks[0]+"1", *clocks[1:]]):
                with self.assertRaises(ValueError):
                    lean.check("\n".join(bad+rows), owners, requests)
            for bad in (rows[1:], rows + rows[-1:], [rows[1], rows[0], *rows[2:]],
                        [*rows[:-1], rows[-1]+"1"], ["error: bad proof", *rows],
                        ["error(lean.unknownIdentifier): missing", *rows]):
                with self.assertRaises(ValueError):
                    lean.check("\n".join(clocks+bad), owners, requests)

    def test_paired_executable(self):
        import check_paired_executable as paired
        code, names = paired.driver()
        self.assertEqual(re.findall(r"^#print axioms (\S+)", code, re.M), names)
        self.assertIn(paired.SWEEP+".EmptyPaired.execution", names)
        self.assertIn(paired.SWEEP+".EmptyPaired.placement", names)
        self.assertIn(paired.SWEEP+".EmptyPaired.output", names)
        self.assertIn(paired.SWEEP+".EmptyPaired.probe_iff", names)
        self.assertIn(paired.SWEEP+".EmptyPaired.continuous", names)
        self.assertNotIn("import HassePairedController", code)
        self.assertNotIn("import HasseInterpolationSite", code)
        for name in ("pairedRecursive", "pairedSample", "pairedCode", "pairedSite", "pairedMachine"):
            self.assertEqual(code.count("def "+name+" :"), 1)
        path = paired.REPORT / "HassePairedController.lean"
        for selection in [["pairedCode", "missing"], ["pairedCode", "pairedCode"]]:
            with self.assertRaises(ValueError):
                paired.pick(path, selection)
        # Synthetic axiom reports for the checker only.
        rows = [f"'{n}' depends on axioms: [propext]" for n in names]
        with redirect_stdout(StringIO()):
            paired.check("\n".join(rows), names)
            for bad in (rows[1:], rows + rows[:1], rows + ["error: failed"],
                        rows + ["warning(lean.deprecated): old proof"],
                        [rows[0].replace("propext", "bogus"), *rows[1:]]):
                with self.assertRaises(ValueError):
                    paired.check("\n".join(bad), names)

    def test_paired_production(self):
        import check_paired_executable as paired
        files, code, names = paired.production()
        self.assertTrue(code.startswith("import HasseDispatchPaired\n"))
        self.assertNotIn("def pairedCode", code)
        self.assertEqual(re.findall(r"^#print axioms (\S+)", code, re.M), names)
        owners = {f.stem for f in files}
        self.assertEqual(len(owners), len(files))
        for module in ("HassePairedController", "HasseInterpolationSite", "HasseDispatchPaired"):
            self.assertIn(module, owners)
            self.assertIn("`"+module, code)
        for name in ("pairedBody_eq", "pairedBody_runs", "pairedTrace", "EmptyPaired.execution"):
            self.assertIn(paired.SWEEP+"."+name, names)
        # A standalone executable log cannot stand in for the combined audit.
        rows = [f"'{n}' depends on axioms: [propext]" for n in names]
        with self.assertRaises(ValueError):
            paired.check_production("\n".join(rows), files, names)

    def test_paired_targets(self):
        import check_paired_executable as paired
        files, code, names = paired.production("headline")
        self.assertEqual({path.stem for path in files if path.stem in paired.DRIVER["HEADLINES"]},
                         set(paired.DRIVER["HEADLINES"]))
        self.assertIn("example : HasseVertexCoverFPT.HasseCoverCountingFPT", code)
        self.assertIn(paired.SWEEP+".commonTime", names)
        self.assertIn(paired.SWEEP+".adaptiveMachine_raw", names)
        files, code, names = paired.production("degree")
        self.assertTrue(code.startswith("import HasseMachineDegree\n"))
        for proof in ("paired_degree", "adaptive_degree", "oneEdge_lower", "proper_machines"):
            self.assertIn(paired.SWEEP+"."+proof, names)

    def test_probe_checkpoint(self):
        from check_probe_checkpoint import compare_stop, recover, without_final
        # Test only the reconciliation logic, without a native receipt.
        xs = [(5, 7), (0, 1), (5, 6), (4, 4)]
        rows = [(1, 5, "sample-interior", b"one\n", 1),
                (7, 9, "final-interior", b"two\n", 2)]
        self.assertEqual(compare_stop(9, xs, rows, 3, [(1, 5)]),
                         sha256(b"one\ntwo\n").hexdigest())
        self.assertEqual(list(without_final(rows, {(7, 9)})), rows[:1])
        for wrong in ({(1, 5)}, {(7, 8)}, {(7, 9), (8, 9)}):
            with self.assertRaises(AssertionError):
                list(without_final(rows, wrong))
        for table, count, pending in [(rows[::-1], 3, []), (rows[:-1], 3, []),
                                      (rows, 4, []), (rows, 3, [(1, 4)])]:
            with self.assertRaises(AssertionError):
                compare_stop(9, xs, table, count, pending)
        with patch("check_probe_checkpoint.rebuild") as build_order:
            for end, logs in [(7, []), (8, ["stale"]), (9, [])]:
                with self.assertRaises(AssertionError):
                    recover(None, 8, end, logs)
            build_order.assert_not_called()
            def pipe():
                build_order.assert_called_once_with("stream")
                yield "stale"
            with self.assertRaises(AssertionError):
                recover("stream", 8, 8, pipe(), streaming=True)

    def test_probe_inverse(self):
        from check_probe_resume import direct, W
        from check_probe_slices import cuts
        origin = W*W//3 + W//5 + 1
        for i in (-1, 0, origin-1, origin+196*W*W, origin+9999*W*W):
            self.assertIsNone(direct(i))
        checked = 0
        for p in range(196):
            points = [a for a, _ in cuts(p, 56 if p % 4 else 32)]
            self.assertIsNone(direct(points[0]-1))
            self.assertIsNone(direct(points[-1]))
            for j, (a, b) in enumerate(zip(points[:-1], points[1:], strict=True)):
                for i in (a, a+255, a+256, a+8191, a+8192, (a+b)//2, b-8192, b-256, b-1):
                    v, bit = divmod(i-a, 256)
                    self.assertEqual(direct(i), (p, j, v//32, v%32, bit))
                    checked += 1
        self.assertEqual(checked, 88200)

    def test_resume_tapes(self):
        from check_probe_resume import dispatch, seek
        for p, scan in [(5, 3), (6, 2), (7, 1), (195, 0)]:
            self.assertEqual(dispatch(p)[-1], scan)

        def corrupt(*args):
            # Preserve both heights and leading zeros in the returned summary.
            pc, tapes, spare = seek(*args)
            first = tapes[0][:-1]+((0, 1, 0),)
            return pc, (first, *tapes[1:]), spare

        with patch("check_probe_resume.seek", side_effect=corrupt), self.assertRaises(AssertionError):
            dispatch(6)

    def test_probe_schedule_cli(self):
        # Inspect the real requests without executing or printing any bit tests.
        path = str(Path(__file__).with_name("check_div_gaps.py"))
        for flags, start, key, parts in [([], 48, 48, 32), (["--later"], 3, 5, 56),
                                         (["--later"], 146, 195, 56),
                                         (["--later", "--parts", "7"], 2, 3, 7)]:
            argv = [path, "unused", "--first", str(start), "--end", str(start+1), *flags]
            with patch.object(sys, "argv", argv), patch("concurrent.futures.ThreadPoolExecutor") as pool:
                submit = pool.return_value.__enter__.return_value.map
                submit.return_value = ()
                run_path(path, run_name="__main__")
                submit.assert_called_once()
                requests = submit.call_args.args[1]
                self.assertEqual([item[0][:2] for item in requests], [(key, i) for i in range(parts)])

    def test_probe_cuts(self):
        from check_probe_slices import plans, predictions, receipts
        from check_div_gaps import record, slices
        check = driver["check_probe_cuts"]
        rows = list(predictions())
        self.assertEqual(len(rows), 9996)
        check("\n".join(rows))
        for bad in (rows[1:], rows[::-1], rows+rows[:1],
                    [*rows[:33], rows[33].replace(" 1 0 ", " 1 1 "), *rows[34:]],
                    [*rows[:-1], rows[-1].rsplit(",", 1)[0]+",0."]):
            with self.assertRaises(ValueError):
                check("\n".join(bad))
        old, new = plans(False)
        self.assertEqual(sum(b-a for _, a, b, *_ in new), 231167117812337052)
        prior = [record(key, want) for key, _, want in slices(old, 32)]
        fresh = [record(key, want) for key, _, want in slices(new[:3], 56)]
        before, after, (p, v, b) = receipts(False, prior, fresh, 3)
        self.assertEqual((len(before), len(after), 8192*p+256*v+b), (1568, 168, 4717696281874296))
        from check_div_receipts import validate
        for bad in (fresh[1:], fresh[::-1], fresh+fresh[:1], prior[:168],
                    [*fresh[:-1], fresh[-1]+"0"]):
            with self.assertRaises(AssertionError):
                validate(new[:3], bad, 56)

    def test_div_receipts(self):
        from check_div_receipts import coordinates, record, schedule, slices, validate
        plan = list(schedule())
        self.assertEqual([(k, a, b, entry, i, scan) for k, a, b, entry, c, i, scan in plan],
                         [coordinates(k) for k in range(49)])
        self.assertEqual(sum(b-a for _, a, b, *_ in plan), 19978521577157154)
        rows = [record(key, out) for key, _, out in slices(plan, 32)]
        spans, (p, v, b) = validate(plan, rows, 32)
        self.assertEqual((len(spans), p*8192+v*256+b), (1568, 19978521577157154))
        for bad in (rows[1:], rows[:-1], rows+rows[:1], rows[::-1],
                    [rows[0].replace(" 793 ", " 794 "), *rows[1:]],
                    [*rows[:-1], rows[-1]+"0"]):
            with self.assertRaises(AssertionError):
                validate(plan, bad, 32)

    @skipUnless(os.environ.get("HASSE_DIV_EXE"), "division gap executable")
    def test_div_bits(self):
        from check_column_index import Columns
        from check_div_gaps import START, band, request, row_start, seek, state
        from check_affine_focus import literal
        exe = os.environ["HASSE_DIV_EXE"]
        c = Columns(True, 19000, 1, 1)
        for scan in range(4):
            start = 2+scan*(c.w+1)
            pc, s, _ = band(True, START, row_start(c, 1), 0, dense=True)
            pc, s, spare = seek(True, pc, s, start-1)
            self.assertFalse(spare)
            cuts = [1, 255, 256, 257, 8191, 8192, 8193, 16384, 16701]
            for n, (word, label, final) in enumerate(literal(True, pc, s, cuts[-1]), 1):
                self.assertEqual((word, label), (793, pc))
                if n in cuts:
                    data, want = request(c, 1, scan, start, start+n)
                    self.assertEqual(want, (n, scan, word, *state(final)))
                    raw = subprocess.check_output([exe], input=data, text=True)
                    self.assertEqual(tuple(map(int, raw.split())), want)
            self.assertEqual(n, cuts[-1])
            for tape in (0, 1):
                for fault in (0, 7, 8, 255, 256, 8191, 8192, 16383, 16384, 16639, n-1):
                    bad, _ = request(c, 1, scan, start, start+n, tape, fault)
                    result = subprocess.run([exe], input=bad, text=True, capture_output=True)
                    self.assertEqual(result.returncode, 1, result.stderr)
            for field in (0, 1, 2, 3, 4, 5, 6):
                fields = data.split()
                fields[field] = str(0 if field == 0 else int(fields[field])+1)
                result = subprocess.run([exe], input=" ".join(fields), text=True, capture_output=True)
                self.assertEqual(result.returncode, 1, result.stderr)

    def test_double_lanes(self):
        from check_double_lanes import audit
        from check_double_steps import M, request, route, slices
        path = route(M, 0)
        rows = []
        for j, cut in enumerate(slices(M)):
            _, (a, b), _ = request(path, *cut)
            rows.append(" ".join(map(str, ("Slice", j, *cut, "local", a, b, "issued", b-a))))
        self.assertEqual(audit(rows), (622091940050, 16450, 61145,
                         {5: 15, 7: 2038470870010309, 39: 4076941740020618, 199: 4076941740020618}))
        for broken in (rows[1:], rows[:-1], rows*2, rows[::-1], rows[:149]+rows[150:],
                       [*rows[:-1], rows[-1].replace("issued", "skipped")]):
            with self.assertRaises(AssertionError):
                audit(broken)

    @skipUnless(os.environ.get("HASSE_ZERO_EXE"), "scalar zeroWord executable")
    def test_zero_prefix(self):
        from check_zero_prefix import Witness, loop, message, scalar
        exe = os.environ["HASSE_ZERO_EXE"]
        tree = loop()[-1]
        for live in (1, 2, 8, 31, 128):
            m = Witness([])
            m.stacks.update(pw=[True]*live, base=[True], z=[False])
            for steps in sorted({0, 1, 2, 2*live-1, 2*live}):
                while m.clock < steps:
                    if m.clock % 2:
                        m.run(tree[2])
                    else:
                        self.assertTrue(m.issue(tree[1]))
                    self.assertEqual(m.codes[-1], (8, 39)[m.clock % 2])
                self.assertEqual(scalar(exe, live, steps, (39, 8)),
                                 (steps, steps % 2, *(len(m.stacks[k]) for k in ("pw", "base", "z"))))
        raw = message(9, 18, (39, 8))
        for i, j in [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
                     (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4)]:
            data = raw.splitlines()
            row = data[i].split()
            row[j] = str(int(row[j])+1)
            data[i] = " ".join(row)
            result = subprocess.run([exe], input=chr(10).join(data), text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("Assertion", result.stderr)

    def test_combine_width_receipts(self):
        from check_double_lanes import combine
        start = 10774805354770476
        end = start+2**37
        scalar = ["First zero loop, begin, remaining marks, words 10774805354770476 2329680994297495 (39, 8)",
                  "Scalar end, steps, PC, pw, base, z 10774942793723948 137438953472 0 2329612274820759 "
                  "68719476737 68719476737"]
        words = {5: 15, 7: 2038470870010309, 39: 4076941740020618, 199: 4076941740020618}

        def simulated(a, b):
            return [f"Terms {t} added, distinct, missing, gaps, first gap "
                    f"({sum(words.values())}, {n}, {10**25}, {g}, ({a}, {b}))"
                    for t, n, g in [(2, 10774805362856093, 6836), (49, 10774805494318868, 73035)]]

        rows = simulated(start, end+1)
        final = list(combine(words, rows, scalar))
        self.assertEqual(final[-1], (49, 582588583220780, 10774942933272340, 10**25-2**37,
                                     73035, (end, end+1)))
        for bad in (rows[::-1], rows[1:], simulated(start+1, end+1), simulated(start, end)):
            with self.assertRaises(AssertionError):
                list(combine(words, bad, scalar))
        with self.assertRaises(AssertionError):
            list(combine(words, rows, [scalar[0], scalar[1]+"0"]))

    def test_guide_files(self):
        from check_guide_files import self_check
        self.assertEqual(self_check(), (784, 2352, 8))

    def test_width_packets(self):
        from check_width_packets import dense_check, packets, replay
        from check_width_route import route
        self.assertEqual(dense_check(), 230735)
        path = route(66283, 0)
        xs = list(packets(66283))
        self.assertEqual(replay(path, xs)[0], 10774805353672819)
        for j, (rows, bands) in enumerate(xs):
            def changed(n, bs):
                return xs[:j]+[(n, bs)]+xs[j+1:]
            for k, (count, word) in enumerate(bands):
                # Include the final failed pop and every product interior.
                for b in ((count+1, word), (count, word+1)):
                    with self.assertRaises(AssertionError):
                        replay(path, changed(rows, bands[:k]+[b]+bands[k+1:]))
            for n in (rows-1, rows+1):
                with self.assertRaises(AssertionError):
                    replay(path, changed(n, bands))

    def test_nonempty_packets(self):
        from check_width_packets import dense_check, packets, read_word, replay
        from check_width_route import route
        cases = [(m, n) for m in (3, 4) for n in range(1, 5)]
        self.assertEqual(dense_check(cases), 765094)
        for m, n in cases:
            path = route(m, n)
            xs = list(packets(m, n))
            self.assertEqual(len(xs), 12)
            self.assertEqual(sum(len(bs) for _, bs in xs), 103)
            self.assertIsNone(read_word(xs, -1))
            self.assertEqual(read_word(xs, 0), 199)
            self.assertEqual(read_word(xs, n), 5)
            self.assertEqual(read_word(xs, 2*n+2), 9)
            self.assertEqual(read_word(xs, path.ticks-1), 5)
            self.assertIsNone(read_word(xs, path.ticks))
            with self.assertRaises(AssertionError):
                replay(path, list(packets(m, n-1)))
            with self.assertRaises(AssertionError):
                replay(path, xs[:-1])

    def test_width_index_receipts(self):
        from check_width_packets import index_predictions, view_prediction
        rows = list(index_predictions())
        view = view_prediction()
        self.assertEqual(len(rows), 6)
        self.assertTrue(view.startswith("WidthViews start 1092163 probes 74 words 5,9,199,"))
        self.assertTrue(view.endswith(",5,39,39,5,39,199,199,5,7."))
        self.assertEqual([len(row.split()[-1].split(",")) for row in rows], [65]+[68]*5)
        check = driver["check_width_indexes"]
        check("\n".join([*rows, view]))
        for bad in (rows, [*rows, view, view], [*rows[1:], view], [*rows[::-1], view],
                    [*rows, view.replace(",7.", ",5.")],
                    [rows[0].replace("bands 101", "bands 103"), *rows[1:], view],
                    [*rows[:-1], rows[-1].replace("199,9", "9,199", 1), view]):
            with self.assertRaises(ValueError):
                check("\n".join(bad))

    def test_symbolic_width(self):
        from check_width_polynomials import M, cases, present, reader, verify
        from check_width_route import route
        from copy import deepcopy
        sizes = list(cases())
        for n, plan in sizes:
            ticks = verify(n, plan)
            for t in [0, 1, 3, 37, 66283]:
                evaluate = lambda p: sum(c*t**len(k) for k, c in p.items())
                self.assertEqual(evaluate(ticks), route(M, evaluate(n)).ticks)
            for j in (2, 6, 9):
                count, bands = plan[j]
                bad = deepcopy(plan)
                bad[j] = count, [*bands[:-1], (1, 39)]
                with self.assertRaises(AssertionError):
                    verify(n, bad)
                bad[j] = count+1, bands
                with self.assertRaises((AssertionError, ValueError)):
                    verify(n, bad)
        t = reader["var"]("t")
        for bad in [t, 1+(-1)*t]:
            with self.assertRaises(AssertionError):
                present(bad)

    def test_strict_width_receipt(self):
        from check_width_packets import strict_predictions
        rows = list(strict_predictions())
        self.assertEqual(len(rows), 6)
        self.assertEqual(rows[0], "StrictWidth n 0 start 1092163 stop 10774805354764982 "
                         "cuts 1,2,3,5387402676836409,10774805353672818,10774805353672819 "
                         "words 5,5,9,199,7,5.")
        for n, row in enumerate(rows[1:], 1):
            self.assertIn(f"cuts 1,{2*n+2},{2*n+3},", row)
            self.assertIn(" words 199,5,9,", row)
        check = driver["check_strict_width"]
        check("\n".join(rows))
        for bad in (rows[1:], rows[::-1], rows+[rows[-1]], [rows[0].replace("5,5,9", "5,5,7"), *rows[1:]],
                    [*rows[:-1], rows[-1].replace("cuts 1,", "cuts 0,")]):
            with self.assertRaises(ValueError):
                check("\n".join(bad))

    def test_width_packet_receipt(self):
        from check_width_packets import prediction
        row = prediction()
        check = driver["check_width_packets"]
        self.assertEqual(row, "WidthPackets start 1092163 packets 12 bands 101 "
                              "stop 10774805354764982 width 2329680994297496.")
        check(row)
        for wrong in ("", row+"\n"+row, *(row.replace(n, "0") for n in row[:-1].split()[2::2])):
            with self.assertRaises(ValueError):
                check(wrong)

    def test_tandem_receipts(self):
        from check_width_stream import predictions
        check = driver["check_tandem"]
        width, tail = predictions(True)
        self.assertIn("cube 8788759746", width)
        self.assertIn("halt 54806021878359603266699481585837885", tail)
        for full in (False, True):
            rows = list(predictions(full))
            check("\n".join(rows), full=full)
            for bad in (rows[:-1], rows+rows, [tail, width], [width.replace("mismatch ", "mismatch 9"), *rows[1:]],
                        list(predictions(not full))):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)
        with self.assertRaises(ValueError):
            check(width+"\n"+tail.replace("short ", "short 9"), full=True)

    def test_width_ledger(self):
        from check_width_ledger import prefix, extend
        self.assertEqual(prefix(), (1092163, 530271, 132569, 18591266))
        self.assertEqual(extend(False), (17499100, 26682377, 3256448121114689258627894330917055, 6837))
        self.assertEqual(extend(True), (17499100, 158145152, 54806021878359603266699481427692733, 73036))

    def test_width_ledger_receipts(self):
        from check_width_ledger import predictions
        check = driver["check_width_ledger"]
        for full in (False, True):
            rows = list(predictions(full))
            data = "\n".join(rows)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for bad in [rows[:-1], rows[1:], rows+rows[:1], rows[::-1]]:
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)
            for field in ("setup", "rows", "stride", "stop", "added", "through", "distinct", "gaps"):
                with self.assertRaises(ValueError):
                    check(data.replace(f" {field} ", f" {field} 9", 1), full=full)

    def test_boundary_receipts(self):
        from check_paired_scans import boundaries
        check = driver["check_boundaries"]
        for full in (False, True):
            rows = list(boundaries(full))
            self.check_formula_rows("PairedBoundary", rows, count=10098 if full else 600)
            data = "\n".join(rows)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for bad in (data.replace(" 4096 ", " 4095 ", 1), data.replace("*", "*0", 1)):
                with self.assertRaises(ValueError):
                    check(bad, full=full)

    def test_scan_receipts(self):
        from check_paired_scans import predictions
        check = driver["check_scans"]
        for full in (False, True):
            rows = list(predictions(full))
            self.assertEqual(len(rows), 10098 if full else 600)
            data = "\n".join(rows)
            check(data, full=full)
            head = rows[0][:-1].split()
            _, pos, direction, z, end, start, i, scan, words = head
            cells = words.split(",")
            cells[8], cells[9] = cells[9], cells[8]
            for field, value in [(1, int(pos)+1), (2, "F" if direction == "R" else "R"),
                                 (3, int(z)+1), (4, int(end)-1), (5, int(start)+1),
                                 (6, int(i)-1), (7, int(scan)^2), (8, ",".join(cells))]:
                mutated = head.copy()
                mutated[field] = str(value)
                with self.assertRaises(ValueError):
                    check(data.replace(rows[0], " ".join(mutated)+"."), full=full)
            for bad in (rows[:-1], rows+[rows[-1]], [rows[1], rows[0], *rows[2:]]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)

    def test_word_runs(self):
        from check_word_runs import dense_check, literal, observations
        self.assertEqual(dense_check(), (934, 2069564))
        self.assertEqual(observations(False), observations(True)[:2])
        self.assertEqual([(i, r.count, r.first, r.last) for i, r in observations(True)], [
            (0, 4000062289176847217, 6, 9), (2, 13908195557925668380, 6, 5),
            (49, 625957327019178971757, 6, 5)])
        self.assertEqual(literal([6, 6, 7, 7, 6]).count, 3)
        self.assertEqual(literal([6, 7, 6, 7, 6]).count, 5)

    def test_run_receipts(self):
        from check_word_runs import predictions
        check = driver["check_word_runs"]
        for full in (False, True):
            rows = list(predictions(full))
            data = "\n".join(rows)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for bad in (rows[:-1], rows+[rows[0]], rows[::-1]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)
            for line in rows:
                parts = line[:-1].split()
                for j in (2, 4, 6, 8, 10, 12):
                    bad = parts.copy()
                    bad[j] = str(int(bad[j])+1)
                    with self.assertRaises(ValueError):
                        check(data.replace(line, " ".join(bad)+"."), full=full)

    def test_step_guards(self):
        from check_word_path import check, dense_check
        self.assertEqual(check(), (29204, 7096, 36300))
        self.assertEqual(dense_check(), (36, 58536))
        validate = driver["check_guards"]
        msg = "StepGuard accepted 29204 rejected 7096 mutations 36300."
        validate(msg)
        for wrong in ("", msg+"\n"+msg, *(msg.replace(n, "0") for n in ("29204", "7096", "36300"))):
            with self.assertRaises(ValueError):
                validate(wrong)

    def test_approach_coverage(self):
        from check_paired_scans import approaches, approach_coverage
        self.assertEqual(sum(approach_coverage(False).values()), 153600)
        self.assertEqual(sum(approach_coverage(True).values()), 2585088)
        self.assertEqual(list(approaches(False)), list(approaches(True))[:600])

    def test_approach_receipts(self):
        from check_paired_scans import approaches
        check = driver["check_approaches"]
        for full in (False, True):
            rows = list(approaches(full))
            data = "\n".join(rows)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for bad in (rows[:-1], rows+[rows[0]], [rows[1], rows[0], *rows[2:]]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)
            for i in range(1, 5):
                fields = rows[-1][:-1].split()
                fields[i] = str(int(fields[i])+1)
                with self.assertRaises(ValueError):
                    check(data.replace(rows[-1], " ".join(fields)+"."), full=full)

    def test_step_fronts(self):
        from check_step_front import check
        self.assertEqual(check(), (9075, 6211, 36, 11))
        validate = driver["check_fronts"]
        msg = "StepFront 9075 paths 6211."
        validate(msg)
        for wrong in ("", msg+"\n"+msg, msg.replace("9075", "9074"), msg.replace("6211", "6210")):
            with self.assertRaises(ValueError):
                validate(wrong)

    def test_penultimate_coverage(self):
        from check_penultimate_rows import coverage, dense_check, rows
        self.assertEqual(dense_check(), (464, 28666))
        self.assertEqual(coverage(False), (44575, 1397808596578453876))
        self.assertEqual(coverage(True), (2232497, 23525118680413897208))
        self.assertEqual(rows(False), rows(True)[:251])

    def test_penultimate_receipts(self):
        from check_first_rows import predictions as first
        from check_penultimate_rows import predictions
        from check_last_rows import predictions as last
        check = driver["check_penultimate_rows"]
        for full in (False, True):
            lines = [s for triple in zip(first(full), predictions(full), last(full), strict=True)
                     for s in triple]
            data = "\n".join(lines)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for bad in (lines[:1]+lines[2:], lines+[lines[1]], [lines[0], lines[2], lines[1], *lines[3:]]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)
            for i in (1, len(lines)-2):
                fields = lines[i][:-1].split()
                for j in range(1, len(fields)):
                    changed = fields.copy()
                    changed[j] = "0"
                    with self.assertRaises(ValueError):
                        check(data.replace(lines[i], " ".join(changed)+"."), full=full)

    def test_last_row_coverage(self):
        from check_last_rows import coverage, dense_check, rows
        self.assertEqual(dense_check(), (252, 11770))
        self.assertEqual(coverage(False), (45194, 49, 45145, 1397808596578453508))
        self.assertEqual(coverage(True), (2246780, 50, 2246730, 23525118680413887924))
        self.assertEqual(rows(False), rows(True)[:251])

    def test_last_row_receipts(self):
        from check_last_rows import predictions
        check = driver["check_last_rows"]
        for full in (False, True):
            lines = list(predictions(full))
            data = "\n".join(lines)
            check(data, full=full)
            with self.assertRaises(ValueError):
                check(data, full=not full)
            for bad in (lines[:-1], lines+[lines[0]], [lines[1], lines[0], *lines[2:]]):
                with self.assertRaises(ValueError):
                    check("\n".join(bad), full=full)
            # Both scan pairs of the first division and the last product.
            for row in (lines[0], lines[-2]):
                fields = row[:-1].split()
                for i, token in enumerate(fields[1:], 1):
                    changed = fields.copy()
                    values = token.split(",")
                    values[-1] = str(int(values[-1])+1)
                    changed[i] = ",".join(values)
                    with self.assertRaises(ValueError):
                        check(data.replace(row, " ".join(changed)+"."), full=full)
            # Preserve every frequency but swap the first distinct pair.
            fields = lines[0][:-1].split()
            cells = fields[5].split(",")
            self.assertNotEqual(cells[0], cells[1])
            cells[0], cells[1] = cells[1], cells[0]
            fields[5] = ",".join(cells)
            with self.assertRaises(ValueError):
                check(data.replace(lines[0], " ".join(fields)+"."), full=full)

    def test_affine_reject_crossing(self):
        model = run_path(str(Path(__file__).with_name("check_affine.py")))
        # The top run disappears on only one of the two endpoints.
        self.assertIsNone(model["band"](False, ("start",), [((0, 2, -1),)], 1, False))
        # The two operand runs exchange order; the proposed batch overruns one.
        r = [(), ((1, 3, 2),), ((0, 4, 0),), (), (), ()]
        self.assertIsNone(model["band"](False, ("mul", 0, 0, 0), r, 1, False))

    def test_width_index(self):
        model = run_path(str(Path(__file__).with_name("check_width_route.py")))
        rows = list(model["predictions"]())
        self.check_formula_rows("WidthRoute", rows, count=6)
        self.assertEqual(rows[0], "WidthRoute n 0 start 1092163 ticks 10774805353672819 "
                         "end 10774805354764982 reader 5494 probes 65 heights 0,10638405,167,6661433,"
                         "6760869,303147686669,26645759324539663,144987467403,"
                         "1310412611206133,1310412607626839.")
        for n, row in enumerate(rows):
            path = model["route"](66283, n)
            self.assertEqual(path.families, 71 if not n else 73)
            self.assertIn(f"probes {68 if n else 65} ", row)
            self.assertEqual(path.edge(path.ticks-1)[2], False)
            with self.assertRaises(IndexError):
                path.edge(path.ticks)

    def test_width_dense(self):
        model = run_path(str(Path(__file__).with_name("check_width_route.py")))
        self.assertEqual(sum(model["dense"](m, n) for m in range(4) for n in range(4)), 137444)

    def test_width_rejects_wrong_branch(self):
        model = run_path(str(Path(__file__).with_name("check_width_route.py")))
        with self.assertRaisesRegex(AssertionError, "nonuniform"):
            bool(model["Marks"]([1, 2, 0, 4]))
        start = ((3,)+(0,)*9,)
        for arm in [(".jump", True), (".put", "size", True, (".jump", True))]:
            wrong = (".loop", (".take", "size", {True: arm, None: (".jump", True)}), (".nop",))
            with self.assertRaises(AssertionError):
                model["index"](wrong, start)

    def test_packed_windows(self):
        model = run_path(str(Path(__file__).with_name("check_packed.py")))
        rows = list(model["predictions"]())
        self.check_formula_rows("Packed", rows, count=6)
        self.assertEqual(rows[0], "Packed n 0 records 49 blocks 384 start 1063773052897491358313679454236471 "
                                  "empty 1063773052897491360643360448533967 restored 8,2329680994297496,2329680994297488 "
                                  "areas 5427413535190971919751546167512,8141120302786457879627319251268,"
                                  "5427413535190971919751546167512.")
        self.assertIn("records 54 blocks 1924", rows[-1])
        for old, new in [("384 start", "383 start"), ("448533967 ", "448533966 "),
                         ("restored 8,", "restored 7,"), ("areas 54274", "areas 54275")]:
            with self.assertRaises(ValueError):
                driver["check_formulas"]("\n".join(rows).replace(old, new), "Packed", rows, count=6)

    def test_symbolic_copy(self):
        model = run_path(str(Path(__file__).with_name("check_packed.py")))
        check, primitive = model["check_copy"], model["primitive"]
        tree = primitive("copyAll", "pw", "qw", "t1")
        for width in [*range(10), 2_329_680_994_297_496]:
            check(width, tree)
        with self.assertRaises(AssertionError):
            bool(model["AffineMarks"](0, 1))
        with self.assertRaises(AssertionError):
            check(12, primitive("copyAll", "pw", "t1", "qw"))
        with self.assertRaises(AssertionError):
            check(12, (".seq", tree[1], tree[1]))
        bad = (".take", "t1", {**tree[2][1][2], None: (".jump", True)})
        with self.assertRaises(AssertionError):
            check(12, (".seq", tree[1], (".loop", bad, (".nop",))))

    def test_copy_totals(self):
        model = run_path(str(Path(__file__).with_name("check_packed.py")))
        tree = model["primitive"]("copyAll", "pw", "qw", "t1")

        class Dense(model["Machine"]):
            def tick(self):
                super().tick()
                for i, key in enumerate(("pw", "qw", "t1")):
                    self.areas[i] += len(self.stacks[key])

        for width in [*range(12), 65, 1024]:
            machine = Dense([], 2*width+2)
            machine.areas = [0, 0, 0]
            machine.stacks["pw"] = [True]*width
            machine.run(tree)
            self.assertEqual(machine.clock, 2*width+2)
            self.assertEqual(tuple(machine.areas), model["check_copy"](width, tree))

    def test_packed_zero_and_crossing(self):
        model = run_path(str(Path(__file__).with_name("check_packed.py")))
        for width in range(10):
            for i in range(width+1):
                self.assertEqual(model["window"](width, i, width-i), (0, width, width))
                self.assertEqual(model["window"](width, i, 2*width+1-i), (width, width, 0))
        with self.assertRaises(AssertionError):
            model["window"](8, 9, 0)
        with self.assertRaises(AssertionError):
            model["Marks"](1).append(False)

    def test_step_predictions(self):
        model = run_path(str(Path(__file__).with_name("check_steps.py")))
        rows = list(model["predictions"]())
        self.assertEqual(rows[0], "Steps n 0 setup 1622371 empty 1688655,1821224 live 1887509 "
                                  "product 132566 adaptive 168 count 1.")
        self.assertEqual(rows[-1], "Steps n 5 setup 3163606 empty 3561305,4356704 live 4754404 "
                                   "product 795396 adaptive 13978 count 120.")
        self.check_formula_rows("Steps", rows, count=6)
        for old, new in [("1821224", "1821223"), ("132566", "132565"), ("adaptive 168", "adaptive 169")]:
            with self.assertRaises(ValueError):
                driver["check_formulas"]("\n".join(rows).replace(old, new), "Steps", rows, count=6)

    def test_entry_predictions(self):
        model = run_path(str(Path(__file__).with_name("check_entry.py")))
        rows = list(model["predictions"]())
        self.assertIn("first 63 grid 758147 scale 333893 marks 49 last 94 count 1", rows[0])
        self.assertIn("first 2653 grid 973707 scale 333893 marks 54 last 11239 count 120", rows[-1])
        self.assertIn("local 54806021878359603266699481585837822 records", rows[0])
        self.assertTrue(rows[0].endswith("paired 54806021878359603266699481585837885."))
        for n, row in enumerate(rows):
            records = row.split(" records ")[1].split(" paired ")[0].split(",")
            self.assertEqual(len(records), n+49)
            self.assertEqual(int(records[0]), (3**(n+1)-1)//2)
        self.check_formula_rows("Entry", rows, count=6)
        with self.assertRaises(ValueError):
            driver["check_formulas"]("\n".join(rows).replace("364,5187", "364,5186"),
                                     "Entry", rows, count=6)

    def test_entry_distance(self):
        model = run_path(str(Path(__file__).with_name("check_entry.py")))
        for n in range(64):
            first, grid, front = model["entry_charges"](n)
            cover = (5*n**4+5*n**3+26*n**2+38*n+24)//2
            width = (2*n+2) + n*(2*n+3)+n+2 + 2 + (n+1) + 3*(n*n+2)+2
            self.assertEqual(first, n+1 + width + cover+7 + 4 + 26*n+24)
            self.assertEqual(front-grid, n+60+333893)

    def test_entry_arithmetic(self):
        model = run_path(str(Path(__file__).with_name("check_entry.py")))
        self.assertEqual(model["sample"](30, 2, 3), (79, 45892))
        divide = model["divide"]
        self.assertEqual(divide(5, -6, -3), (2, 216))
        for num, den in [(1, 0), (1, 2), (16, 1), (-4, 2)]:
            with self.assertRaises(AssertionError):
                divide(5, num, den)

    def test_drain_predictions(self):
        model = run_path(str(Path(__file__).with_name("check_drain.py")))
        rows = list(model["predictions"]())
        self.assertEqual(len(rows), 10)
        self.assertIn("entry 63 marks 49 last 94 value 1 count 1", rows[0])
        self.assertIn("entry 2154 marks 4096 last 2656 value 3 count 3", rows[6])
        self.assertIn("last 25561 value 15 count 360", rows[-1])
        self.check_formula_rows("Drain", rows)

    def test_drain_rejects_wrong_counter_and_missing_test(self):
        model = run_path(str(Path(__file__).with_name("check_drain.py")))
        loop = model["last_loop"]()
        returned = {".work.out": [True, False]}
        for marks in (0, 1, 19):
            model["private"](loop, returned, marks)
            with self.assertRaises(AssertionError):
                model["private"]((".nop",), returned, marks)
        wrong = model["flow"].program("dropAll", arguments=["lag.wid"])
        with self.assertRaises(AssertionError):
            model["private"](wrong, returned, 5)
        self.assertEqual(model["rightmost"](".seq (p a) (.seq (q (f x)) (dropAll (l .kn)))"),
                         "dropAll ( l .kn )")

    def test_full_core_last_visit(self):
        model = run_path(str(Path(__file__).with_name("check_drain.py")))
        rows = list(model["full_predictions"]())
        self.assertIn("outside 2594 visits 1 index 1 subtotal 0", rows[0])
        self.assertIn("visits 6 index 177 subtotal 5 last 62231 count 6", rows[1])
        self.check_formula_rows("FullDrain", rows, count=2)

    def test_automatic_budgets(self):
        auto = run_path(str(Path(__file__).with_name("check_segments.py")))["automatic_row"]
        for steps, level in [(0, 0), (1, 0), (2, 1), (3, 2), (4, 2), (5, 3), (4810, 13)]:
            self.assertEqual(auto("case", steps),
                             f"Automatic case level {level} transitions {steps}.")
        check = driver["check_schedules"]
        expected = [auto("reverse", 4810), auto("reverse", 4837)]
        check("\n".join(expected), expected)
        with self.assertRaises(ValueError):
            check("\n".join(reversed(expected)), expected)

    def test_segment_and_clock_pairs(self):
        predict = run_path(str(Path(__file__).with_name("check_segments.py")))["predictions"]
        expected = list(predict())
        self.assertEqual(len(expected), 21)
        self.assertTrue(expected[-1].endswith("censuses 2 copies 2,4,4,4,4,2."))
        check = driver["check_schedules"]
        check("\n".join(expected), expected)
        for i, line in enumerate(expected):
            for replacement in ([], [line, line], [line + " extra"]):
                with self.assertRaises(ValueError):
                    check("\n".join(expected[:i] + replacement + expected[i+1:]), expected)
        with self.assertRaises(ValueError):
            check("\n".join(reversed(expected)), expected)


if __name__ == "__main__":
    main()
