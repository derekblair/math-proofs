"""Synthetic queue receipts. No compiler subprocess or proof verification."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch

from check_clock_lean import Scope
import check_clock_queue as queue


class QueueTests(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name) / "queue"
        paths = [self.work.parent / f"{n}.lean" for n in "AB"]
        for path in paths:
            path.write_text("theorem x : True := trivial" if path.stem == "A" else "def y := 1")
        lean = patch.object(queue, "LEAN", self.work.parent / "lean")
        lean.start()
        self.addCleanup(lean.stop)
        self.stages = [("Early", Scope(paths[:1], ["x"], 1, "driver one", "early")),
                       ("Full", Scope(paths, ["x"], 1, "driver two", "full"))]
        self.state = dict(compiler="fixture", flags=queue.FLAGS, packages={},
                          sources={p.name: queue.digest(p) for p in paths})
        self.calls = []

    def produce(self, command, env, out, fd):
        name = Path(command[-1]).stem
        self.calls.append(name)
        self.assertEqual(command[:5], ["fixture", f"-M{queue.memory_mb(queue.socket.gethostname())}", "-j2", "--trust=0",
                                       "-DwarningAsError=true"])
        objects = sorted(p.stem for p in Path(env["LEAN_PATH"]).glob("*.olean"))
        expected = {"A": [], "Early": ["A"], "B": ["A"], "Full": ["A", "B"]}
        self.assertEqual(objects, expected[name])
        if "-o" in command:
            (out / command[-2]).write_text("object "+name)
            output = ""
        else:
            n = len(objects)
            owned = "Owned A true [propext] x\n" + ("Owned B false [] y\n" if n == 2 else "")
            output = (f"{owned}{n} modules, {n} stored entries, {n} declarations, 1 theorem entries\n"
                      f"Replay scope {n} eligible, 0 recursive companions\nAxiom union [propext]\n"
                      f"'x' depends on axioms: [propext]\n{name.lower()}\n")
        (out / "run.json").write_text(json.dumps(dict(command=command, exit=0)))
        (out / "lean.log").write_text(output)

    def build(self, resume=False, writer=None):
        with redirect_stdout(StringIO()), patch.object(queue, "run", writer or self.produce):
            return queue.queue(self.work, self.stages, self.state, {}, None, resume=resume)

    def test_resume(self):
        def interrupt(*args):
            self.produce(*args)
            if self.calls[-1] == "B":
                raise InterruptedError
        with self.assertRaises(InterruptedError):
            self.build(writer=interrupt)
        self.assertEqual(self.calls, ["A", "Early", "B"])
        self.assertFalse((self.work / "done/B").exists())
        chain = self.build(True)
        self.assertEqual(self.calls, ["A", "Early", "B", "B", "Full"])
        self.calls.clear()
        self.assertEqual(self.build(True), chain)
        self.assertFalse(self.calls)
        with self.assertRaises(FileExistsError):
            self.build()

    def test_deferred_cli_resume(self):
        # Use identical synthetic stages to isolate the order recorded by main().
        compiler = self.work.parent / "bin" / "fixture"
        compiler.parent.mkdir()
        compiler.touch()
        init = self.work.parent / "lib/lean/Init.olean"
        init.parent.mkdir(parents=True)
        init.touch()
        queue.LEAN.mkdir()
        (queue.LEAN / "lean-toolchain").write_text("leanprover/lean4:v4.35.0")
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()), \
                patch.object(queue, "snapshot", return_value=self.state), \
                patch.object(queue, "audit_stages", return_value=self.stages) as stages, \
                patch.object(queue, "run", self.produce), patch.object(queue, "guard"), \
                patch.object(queue.subprocess, "check_output", return_value="Lean (version 4.35.0, fixture)"):
            work = Path(tmp) / "queue"
            argv = ["check_clock_queue.py", str(work), "--compiler", str(compiler)]
            with patch("sys.argv", [*argv, "--defer-batches"]):
                queue.main()
            stages.assert_called_once_with(False, [], counts_first=False, defer_batches=True, grid_last=False)
            self.assertTrue(json.loads((work / "inputs.json").read_text())["defer_batches"])
            self.calls.clear()
            for order in ([], ["--counts-first"], ["--grid-last"]):
                with patch("sys.argv", [*argv, "--resume", *order]), self.assertRaisesRegex(
                        ValueError, "changed inputs"):
                    queue.main()
            with patch("sys.argv", [*argv, "--resume", "--defer-batches"]):
                queue.main()
            self.assertFalse(self.calls)

    def test_drift(self):
        self.build()
        self.calls.clear()
        for field in ("sources", "compiler", "flags", "packages"):
            with patch.dict(self.state, {field: "changed"}), self.assertRaises(ValueError):
                self.build(True)
        for name in ("A/A.olean", "A/lean.log", "A/receipt.json", "B/run.json",
                     "Early/Early.lean", "Full/lean.log"):
            path = self.work / "done" / name
            original = path.read_bytes()
            path.write_bytes(original+b"!")
            with self.assertRaises(ValueError):
                self.build(True)
            path.write_bytes(original)
        (self.work / "done/Early").rename(self.work / "moved")
        with self.assertRaisesRegex(ValueError, "contiguous"):
            self.build(True)
        self.assertFalse(self.calls)

    def test_bad_log(self):
        def warning(*args):
            self.produce(*args)
            (args[2] / "lean.log").write_text("warning: failed")
        with self.assertRaisesRegex(ValueError, "failed log"):
            self.build(writer=warning)
        self.assertFalse(any((self.work / "done").iterdir()))

    def test_local_reports(self):
        path = self.work.parent / "A.lean"
        path.write_text("-- #print axioms skipped\ntheorem x : True := trivial\n#print axioms x\n")
        self.state["sources"][path.name] = queue.digest(path)
        with self.assertRaisesRegex(ValueError, "expected one report"):
            self.build()
        answer = "'x' depends on axioms: [propext]\n"
        def valid(*args):
            self.produce(*args)
            if self.calls[-1] == "A":
                (args[2] / "lean.log").write_text(answer)
        chain = self.build(True, valid)
        self.assertEqual(self.build(True), chain)
        check = queue.DRIVER["check_module_log"]
        for bad in ("A.lean:9:2: error(lean.unknownIdentifier): failed\n"+answer,
                    answer+"A.lean:9:2: warning(lean.deprecated): failed\n", answer*2, answer.replace("x'", "other'"), answer.replace("propext", "bogus")):
            with self.assertRaises(ValueError):
                check(path, bad)

    def test_local_owner_and_private_names(self):
        path = self.work.parent / "A.lean"
        path.write_text("namespace N\ndef v := 1\nprivate theorem t : True := trivial\n"
                        "#print axioms v\n#print axioms t\nend N\n")
        log = "'N.v' depends on axioms: [propext]\n'_private.A.0.N.t' does not depend on any axioms\n"
        history = queue.Continuity()
        self.assertEqual(history.local(path, log), 2)
        self.assertEqual(history.dependencies, {"N.v": {"propext"}})
        self.assertEqual(history.owned["_private.A.0.N.t"], ("A", True, set()))
        for wrong in (log.replace("N.v", "Other.v"), log.replace("_private.A", "_private.B"),
                      log.replace("_private.A.0.N", "Other")):
            with self.assertRaisesRegex(ValueError, "wrong local owner"):
                history.local(path, wrong)
        for short in ("t", "N.t"):
            self.assertEqual(history.local(path, log.replace("_private.A.0.N.t", short)), 2)

    def test_private_dependency_drift(self):
        path = self.work.parent / "A.lean"
        path.write_text("theorem x : True := trivial\nprivate theorem t : True := trivial\n"
                        "#print axioms t\n")
        history = queue.Continuity()
        history.local(path, "'t' does not depend on any axioms\n")
        log = ("Owned A true [propext] x\nOwned A true [] _private.A.0.t\n"
               "1 modules, 2 stored entries, 2 declarations, 2 theorem entries\n"
               "Replay scope 2 eligible, 0 recursive companions\nAxiom union [propext]\n"
               "'x' depends on axioms: [propext]\nearly\n")
        with redirect_stdout(StringIO()):
            with self.assertRaisesRegex(ValueError, "changed source declaration dependencies"):
                history.check(self.stages[0][1], log.replace("[]", "[propext]"))
            history.check(self.stages[0][1], log)

    def test_ambiguous_or_repeated_requests(self):
        path = self.work.parent / "A.lean"
        for extra in ("def Q.t := 2", "#print axioms N.t", "#print axioms t", "#print axioms z"):
            path.write_text(f"def N.t := 1\n#print axioms t\n{extra}\n")
            with self.assertRaises(ValueError):
                queue.DRIVER["local_requests"](path)

    def test_companion_drift(self):
        def extra(*args):
            self.produce(*args)
            if self.calls[-1] == "Full":
                log = args[2] / "lean.log"
                log.write_text(log.read_text().replace("Owned B false [] y",
                    "Owned B false [] y\nOwned A false [] a\nOwned A false [] a._unsafe_rec")
                    .replace("2 stored entries, 2 declarations", "4 stored entries, 4 declarations")
                    .replace("2 eligible, 0 recursive companions",
                    "3 eligible, 1 recursive companions\nReplay companion A a._unsafe_rec"))
        with self.assertRaisesRegex(ValueError, "changed recursive companions"):
            self.build(writer=extra)
        self.assertFalse((self.work / "done/Full").exists())
        self.build(True)

    def test_dependency_drift(self):
        def changed(*args):
            self.produce(*args)
            if self.calls[-1] == "Full":
                log = args[2] / "lean.log"
                log.write_text(log.read_text().replace("propext", "Quot.sound"))
        with self.assertRaisesRegex(ValueError, "changed source declaration dependencies"):
            self.build(writer=changed)
        self.assertFalse((self.work / "done/Full").exists())

    def test_bad_driver(self):
        def change(*args):
            self.produce(*args)
            if self.calls[-1] == "Early":
                (args[2] / "lean.log").write_text("early\n")
        with self.assertRaises(ValueError):
            self.build(writer=change)
        self.assertEqual(self.calls, ["A", "Early"])

    def test_replaced_import(self):
        def replace(*args):
            self.produce(*args)
            if self.calls[-1] == "B":
                (Path(args[1]["LEAN_PATH"]) / "A.olean").write_text("unexpected")
        with self.assertRaisesRegex(ValueError, "changed object"):
            self.build(writer=replace)
        self.assertNotIn("Full", self.calls)

    def test_source_changed_during_compile(self):
        def modify(*args):
            self.produce(*args)
            (self.work.parent / "A.lean").write_text("other source")
        with self.assertRaisesRegex(ValueError, "changed input"):
            self.build(writer=modify)
        self.assertFalse(any((self.work / "done").iterdir()))

    def test_worktree_lock(self):
        with queue.lock(self.work.parent), self.assertRaises(BlockingIOError):
            with queue.lock(self.work.parent):
                self.fail("second lock succeeded")

    def test_cgroup_limit(self):
        root = self.work.parent
        child = root / "user" / "lane"
        child.mkdir(parents=True)
        member = "0::/user/lane"
        (child / "memory.max").write_text("max")
        (child.parent / "memory.max").write_text("max")
        self.assertIsNone(queue.cgroup_limit(member, root))
        (child.parent / "memory.max").write_text(str(12 << 30))
        (child / "memory.max").write_text(str(32 << 30))
        self.assertEqual(queue.cgroup_limit(member, root), 12 << 30)
        (child / "memory.max").write_text(str(8 << 30))
        self.assertEqual(queue.cgroup_limit(member, root), 8 << 30)
        with self.assertRaises(ValueError):
            queue.cgroup_limit("0::/../escape", root)
        with patch("socket.gethostname", return_value="nibbles"), \
                patch.object(queue, "cgroup_limit", return_value=12 << 30):
            with self.assertRaisesRegex(RuntimeError, "cgroup limit"):
                queue.guard()

    def test_bakkie_scope(self):
        from check_clock_queue_host import main as historical
        self.assertEqual(queue.memory_mb("nibbles"), 24576)
        for host in ("bakkie", "bakkie.local"):
            self.assertEqual(queue.memory_mb(host), 49152)
            with patch("socket.gethostname", return_value=host):
                with self.assertRaisesRegex(RuntimeError, "specific to nibbles"):
                    historical()
                with patch.object(queue, "cgroup_limit", return_value=(48 << 30)-1), \
                        self.assertRaisesRegex(RuntimeError, "below -M49152"):
                    queue.guard()
                with patch.object(queue, "cgroup_limit", return_value=48 << 30):
                    queue.guard()

    def test_host_guard(self):
        with patch("socket.gethostname", return_value="nibbles"):
            for total, available, passed in [(32000, 30000, False), (49152, 28671, False),
                                              (49152, 28672, True)]:
                info = f"MemTotal: {total*1024} kB\nMemAvailable: {available*1024} kB"
                with patch.object(Path, "read_text", return_value=info):
                    if passed:
                        queue.guard()
                    else:
                        with self.assertRaises(RuntimeError):
                            queue.guard()


if __name__ == "__main__":
    main()
