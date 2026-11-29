# Structural and density restrictions for the empty-set-free height-six Frankl problem

The problem here asks for a strict majority in a finite nonempty union-closed family that excludes the empty set and has at most six members in an inclusion chain. This report excludes several regimes, not the full case.

- [Exact pair deletion clique and full-pair branch](frankl-height-six-full-pairs.md), with separate large- and small-case arithmetic checks.
- [Dense exact pair deletions](frankl-height-six-dense-pairs.md), with the shared disjoint-edge charge and thresholds expressed for exact missing pairs.
- [Rank-two lines and large planes](frankl-height-six-two-large-planes.md), a complementary all-singleton-deletions result that assumes short rank-two lines but not many exact pairs.
- [Additional structure](frankl-height-six-structural-restrictions.md) and the Lean union-closed height/VC dimension bound.

The combinatorial and Jensen arguments are written proofs; the Lean companions check designated supporting facts rather than the full density or height-six theorem. Run the JavaScript replays here and check each Lean file individually with Lean 4.34.1 and Mathlib. No priority claim.

- [Rank-three trace and overlap restrictions](frankl-height-six-rank-three-traces.md) eliminate the bounded-size missing-pair-plane subcase asymptotically when the missing-pair graph contains a triangle. The exact local trace replay is `node frankl-rank-three-trace-replay.js`.

- [Projection witness screen](frankl-height-six-projection-pair-screen.md) gives an exact pair-closure test, directed support and packing deductions, and an independent small exact replay.

- [A large pair closure is necessary](frankl-height-six-large-pair-closures.md) excludes bounded pair closures at large ground size with all singleton deletions, without a minimal-counterexample assumption. It proves a cube-root line or square-root plane dichotomy.
