#!/usr/bin/env python3
"""Focused failure controls for replay measurements and axiom acceptance.

Run with: python3 -B lean/test_replay_k4d11.py
These tests launch only short Python children; they do not compile Lean.
"""
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

import replay_k4d11 as replay


class MemoryTests(unittest.TestCase):
    def test_short_child_has_os_measurement_without_proc_samples(self):
        with patch.object(replay, 'peak_poll', lambda *_: None):
            result, sampled, usage, elapsed = replay.run_measured(
                [sys.executable, '-c', 'print("child ran")'], dict(os.environ), 'not-a-lean-tag')
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stdout, 'child ran\n')
        self.assertEqual(sampled, 0)
        self.assertGreater(usage, 0)
        self.assertGreaterEqual(elapsed, 0)

    def test_previous_large_child_does_not_contaminate_small_child(self):
        subprocess.run([sys.executable, '-c', 'x = bytearray(96 * 1024 * 1024)'], check=True)
        with patch.object(replay, 'peak_poll', lambda *_: None):
            result, _, usage, _ = replay.run_measured(
                [sys.executable, '-c', 'pass'], dict(os.environ), 'not-a-lean-tag')
        self.assertEqual(result.returncode, 0)
        self.assertGreater(usage, 0)
        self.assertLess(usage, 64 * 1024)

    def test_waiting_wrapper_accounts_for_lean_child(self):
        code = ('import subprocess, sys; '
                'subprocess.run([sys.executable, "-c", "x = bytearray(40 * 1024 * 1024)"], check=True)')
        with patch.object(replay, 'peak_poll', lambda *_: None):
            result, _, usage, _ = replay.run_measured(
                [sys.executable, '-c', code], dict(os.environ), 'not-a-lean-tag')
        self.assertEqual(result.returncode, 0)
        self.assertGreater(usage, 40 * 1024)

    def test_measurement_launch_errors_fail_closed(self):
        with self.assertRaisesRegex(RuntimeError, 'measurement failed'):
            replay.run_measured(['/nonexistent/replay-test-command'], dict(os.environ), 'unused')

    def test_module_and_audit_gates_reject_unmeasured_and_over_cap(self):
        for name in ('K4D11.Main_D11', 'audit:AuditAxioms', 'audit:AuditTypes'):
            for peak in (0, -1, float('nan'), float('inf'), 1000.001):
                with self.subTest(name=name, peak=peak), self.assertRaises(ValueError):
                    replay.check_peak(name, peak, 1000)
            replay.check_peak(name, 1000, 1000)


class AxiomTests(unittest.TestCase):
    source = '#print axioms A\n#print axioms B\n'
    valid = "'A' depends on axioms: [propext, Classical.choice, Quot.sound]\n'B' does not depend on any axioms\n"

    def test_standard_axioms_and_axiom_free_theorems_pass(self):
        self.assertEqual(replay.check_axioms(self.source, self.valid), 2)

    def test_wrapped_axiom_list_passes(self):
        self.assertEqual(replay.check_axioms(self.source, self.valid.replace(', ', ',\n')), 2)

    def test_committed_audit_covers_all_nineteen_declarations(self):
        root = Path(__file__).resolve().parent
        self.assertEqual(replay.check_axioms((root / 'audit/AuditAxioms.lean').read_text(),
                                            (root / 'axioms.out').read_text()), 19)

    def test_forbidden_axioms_are_rejected(self):
        for axiom in ('sorryAx', 'Lean.ofReduceBool', 'hiddenCustomAxiom'):
            with self.subTest(axiom=axiom), self.assertRaisesRegex(ValueError, 'forbidden'):
                replay.check_axioms(self.source, self.valid.replace('propext', axiom))

    def test_missing_duplicate_unexpected_and_malformed_reports_fail(self):
        for output in ('', self.valid.splitlines()[0], self.valid + self.valid,
                       self.valid.replace("'B'", "'C'"), self.valid.replace('Quot.sound]', 'Quot.sound'),
                       self.valid + '\nsorryAx\n'):
            with self.subTest(output=output), self.assertRaises(ValueError):
                replay.check_axioms(self.source, output)

    def test_type_audit_without_axiom_commands_is_allowed(self):
        self.assertEqual(replay.check_axioms('#check A\n', 'A : Prop\n'), 0)


if __name__ == '__main__':
    unittest.main(verbosity=2)
