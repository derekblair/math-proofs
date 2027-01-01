"""Fork the low one to two stacks, then restore both words."""
import os
import subprocess
from unittest import TestCase, skipUnless


@skipUnless(os.environ.get("HASSE_RESTORE_EXE"), "AVX2 restore executable")
class ForkTests(TestCase):
    def issue(self, data):
        return subprocess.run([os.environ["HASSE_RESTORE_EXE"], "--fork-zeros"],
                              text=True, input=" ".join(map(str, data)), capture_output=True)

    def reject(self, data):
        proc = self.issue(data)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("Assertion", proc.stderr)
        self.assertFalse(proc.stdout)

    def test_copy(self):
        n = 3*65536*8192 + 8192 + 259
        request = [n+4, n, n+1, 3, 3, 0, 1, 2, 0, 1, 168, -1]
        proc = self.issue(request)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stdout, f"{n} 168 1 {n+3} {n+3}\n")
        for fault in (0, 255, 256, 8191, 8192, 65536*8192, n-4, n-3, n-1):
            self.reject([*request[:-1], fault])

    def test_reject(self):
        data = [17, 13, 13, 4, 4, 0, 1, 2, 0, 1, 168, -1]
        for i in range(len(data)):
            bad = data.copy()
            bad[i] += 1
            self.reject(bad)
