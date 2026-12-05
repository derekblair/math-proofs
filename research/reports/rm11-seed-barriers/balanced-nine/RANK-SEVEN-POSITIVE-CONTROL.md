# Positive control for the physical-lift implementations

A 21-point long support meets the exact unsigned Walsh cap with
row 24's short support. Its signs determine the four **synthetic**
frequency targets in this fixture. It is **not** compatible with
the original row-24 targets: direct signed computation gives
defect 75, exceeding the allowed 12.

The vector solver, distance join, and optional pair-stabilizer
solver all return the same physical witness for the synthetic
targets, with exactly one projected and one physical match. The
positive fixture is separate from the q=10 exclusion. The optional
solver minimizes the second support under affine actions fixing
the anchor; the linear lifts still run in full, and spatial
translations preserve absolute Walsh values. It was not used
for the q=10 exclusion.

The independent Python checker verifies unsigned cuts, projected
weights, signed target masks and original defect using integer
arithmetic. Compile the three C++20 solvers and pass their
executable paths as arguments to
`python3 verify-rank7-synthetic-live.py`.
