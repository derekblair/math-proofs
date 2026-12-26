"""Exercise the machine verification driver with synthetic processes only."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
from runpy import run_path
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch


driver = run_path(str(Path(__file__).with_name("check-machine.py")))
build = driver["build"]


class PhaseTests(TestCase):
    def simulate(self, failures=(), *, invalid=()):
        order = [Path(f"M{i}.lean") for i in range(17)]
        graph = {file.stem: [] for file in order}
        graph["M1"] = ["M0"]
        calls = []

        def process(args, **kwargs):
            cmd = args[0]
            if cmd == "leanchecker":
                self.assertEqual(kwargs["env"]["LEAN_NUM_THREADS"], "1")
                cmd = "kernel-" + args[2]
            elif cmd == "lean" and args[-1] != "--version":
                cmd = args[-1].stem
            calls.append(cmd)
            proc = popen.return_value.__enter__.return_value
            proc.stdout = [f"fixture {cmd}\n"]
            proc.returncode = int(cmd in failures)
            return popen.return_value

        def validate(output, *_):
            if output.strip() in invalid:
                raise ValueError("invalid fixture")

        # Even the environment query is mocked. No Lean tools, dependency
        # checkout, or fake compiled files are needed for these tests.
        with TemporaryDirectory(prefix="hasse-check-") as tmp, \
                patch("subprocess.check_output", return_value="/fixture"), \
                patch("subprocess.Popen") as popen, patch.object(Path, "is_file", return_value=True), \
                patch.dict(build.__globals__, check_audit=validate, check_replays=validate), \
                redirect_stdout(StringIO()):
            popen.side_effect = process
            work = Path(tmp) / "objects"
            if failures or invalid:
                with self.assertRaises(SystemExit):
                    build(order, graph, [], work)
            else:
                build(order, graph, [], work)
            logs = {path.stem: path.read_text() for path in (work / "logs").glob("*.log")}
        return calls, logs

    def test_success(self):
        calls, logs = self.simulate()
        self.assertEqual(set(logs), {"summary", "compile", "audit", "kernel", "execution"})
        self.assertEqual(calls[-4:], ["HasseCoverAudit", "kernel-M0", "kernel-M16", "HasseCoverChecks"])
        self.assertIn("kernel replay passed.", logs["summary"])

    def test_kernel_failure_still_runs_next_batch_and_execution(self):
        _, logs = self.simulate(["kernel-M0"])
        self.assertIn("fixture kernel-M16", logs["kernel"])
        self.assertIn("kernel FAILED", logs["summary"])
        self.assertIn("execution PASSED", logs["summary"])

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
        self.assertEqual(set(logs), {"summary", "compile"})


class ReceiptTests(TestCase):
    def test_combined_audit(self):
        # Use all current declaration names to exercise the same spelling
        # and namespace patterns as the Lean driver, with synthetic results.
        requests = re.findall(r"^#print axioms (\S+)", driver["AUDIT"].read_text(), re.M)
        reports = [f"'{name}' does not depend on any axioms" for name in requests]
        reports[0] = f"'{requests[0]}' depends on axioms: [propext, Classical.choice]"
        totals = "2 modules, 8000 stored entries, 7000 declarations, 5000 theorem entries"
        union = "Axiom union [Classical.choice, Quot.sound, propext]"
        check = driver["check_audit"]
        with redirect_stdout(StringIO()):
            check("\n".join([totals, union, *reports]), requests, 2)
        for header in ([totals], [union], [totals, totals, union], [totals, union, union],
                       [totals.replace("2 modules", "1 modules"), union],
                       [totals.replace("8000", "1000"), union],
                       [totals, "Axiom union [propext]"],
                       [totals, "Axiom union [propext, Classical.choice, sorryAx]"]):
            with self.subTest(header=header), self.assertRaises(ValueError):
                check("\n".join([*header, *reports]), requests, 2)
        for replacement in ([], [reports[0], reports[0]],
                            [reports[0].replace("propext", "sorryAx")],
                            ["'Unexpected' does not depend on any axioms"]):
            with self.subTest(first=replacement), self.assertRaises(ValueError):
                check("\n".join([totals, union, *replacement, *reports[1:]]), requests, 2)

    def test_missing_or_duplicate_check(self):
        messages = re.findall(r'^  IO[.]println "([^"]+)"$', driver["CHECKS"].read_text(), re.M)
        self.assertEqual(len(messages), 27)
        check = driver["check_markers"]
        check("\n".join(messages))
        for i, message in enumerate(messages):
            with self.assertRaises(ValueError):
                check("\n".join(messages[:i] + messages[i+1:]))
            with self.assertRaises(ValueError):
                check("\n".join(messages + [message]))

    def test_segment_and_clock_pairs(self):
        predict = run_path(str(Path(__file__).with_name("check_segments.py")))["predictions"]
        expected = list(predict())
        self.assertEqual(len(expected), 12)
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
