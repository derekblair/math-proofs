"""Use replay74.cpp as a streaming checker for the cuts at 46 and 74 edges.

Build in private scratch with c++ -std=c++17 -O3 -march=native replay74.cpp
-o "$TMPDIR/replay74". Pass the resulting executable path to Replay.
"""
from pathlib import Path
import subprocess


class Replay:
    """Keep one checker process for all graphs, with fresh data per graph."""

    def __init__(self, path):
        self.path = Path(path).resolve(strict=True)

    def __enter__(self):
        self.proc = subprocess.Popen([self.path], stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, text=True)
        return self

    def __exit__(self, exc_type, exc, tb):
        self.proc.stdin.close()
        self.proc.stdout.close()
        code = self.proc.wait()
        if code and not exc_type:
            raise subprocess.CalledProcessError(code, self.proc.args)

    def _run(self, g, k, d, t):
        print(len(g), k, d, t, *g, file=self.proc.stdin, flush=True)
        result = []
        for line in self.proc.stdout:
            if line == '.\n':
                return result
            result.append(tuple(map(int, line.split())))
        raise RuntimeError(f'checker stopped on {(g, k, d, t)}')

    def lists(self, g, k, d, t):
        """Ordered row tuples. A budget of -1 selects the maximal-row search."""
        assert 1 <= len(g) <= 21
        return self._run(g, k, d, t)

    def spokes(self, g):
        """Maximum number of compatible maximal rows of a 25- or 26-vertex core."""
        assert len(g) in (25, 26)
        [(best,)] = self._run(g, 7, 0, 0)
        assert 1 <= best < 7
        return best
