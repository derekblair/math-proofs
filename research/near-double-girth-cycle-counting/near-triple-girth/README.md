# Exact counts just below triple girth

A written algorithm and exact finite controls for simple h-cycle counts
with h = 2g+C < 3g, where g is a girth lower bound. See [the proof](PROOF.md)
for the ordinary adjacency-list bound and the faster promised
vertex-transitive case. The method does not apply at h=3g.

Run `python3 replay.py | diff - CONTROL.log` with standard-library Python.
The finite replay checks the signed join and interpolation with a scalar
engine, compares every recovered histogram to literal splits, and compares
whole-graph counts against a separate simple-path DFS.
It does not implement or benchmark asymptotic fast matrix multiplication.
No end-to-end Lean certificate, literature priority, or global-best claim.
