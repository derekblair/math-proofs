# Transverse rank-six class-zero count eighteen: reproducible reduction and partial search

This is the `z=64, h=0` branch of the existing minimum-cut-eight chart for the
balanced-nine nonlinearity-242 search (Lou–Xu–Wang, Open Problem 1). Only
`(p,q)=(13,0)` and `(15,0)` are in scope. It is not a closure of either chart
and not a Lean certificate. In particular, a signed pin here has not passed
the opposite-side constraints and is not a Boolean construction.

Write the active and inactive layer transforms over six bits as `u,v`.
On an inactive support of size `18-p`, base sign `F` fixes the sign of every
point (zero off-base points). Retain it exactly when each coordinate `y`
admits some `c∈{-p,-p+2,…,p}` for which
`s=S(A[y]-3(c+v[y]))≠0` and `S(-3(c-v[y]))=s`. Here `S` assigns +1 to
`{6,-2,-10,-18}`, −1 to their negatives, and 0 elsewhere. This is a necessary
coordinate test: it is not enough for a joint lift.

| p | Inactive subsets tested by an independent direct enumeration | Bank rows | Inactive orbit representatives |
|--:|--:|--:|--:|
| 13 | 749,398 | 2,754 | 33 |
| 15 | 10,660 | 63 | 5 |

An independent Python reconstruction found all 144 linear base stabilizers
by taking a basis inside `A mod 3 ≠ 0` and testing possible images. Each dual
permutes primal points, preserves the signed base, and acts identically on
both layers, so it preserves the chart conditions. The audit checks equality
of each full generated orbit with its bank bucket, not just representative
counts.

For each representative, the active search uses a 41-position mask. For
frequency `y`, let `P_y` be the positions with `F[x](-1)^{x·y}=+1`.
Then `u[y]=2|X∩P_y|-p`. Each row restricts the allowed counts to an exact
bitmask computed from the two palette tests. With `r` remaining selections,
`a` unassigned positions in `P_y`, and `b` outside, the row can add between
`max(0,r-b)` and `min(r,a)` points. Intersect with the allowed counts;
an empty intersection rejects, and extreme counts can fix either whole
group. Remaining binary decisions split exhaustively. Each leaf rechecks all
64 rows, then checks mass alignment `Σ_y s[y]u[y]=8p`, degree at most two
by Boolean Möbius transform, bent magnitude 8 by Walsh transform, and
prescribed active signs. Preliminary p13 shards produce signed pins; the
opposite test is still required.

To replay, recover the tree from the existing
`m25-r6-j0-k18-interior` archive (same base and existing opposite checker).
Place the attached sources next to that tree, stripping the prefix
`m25-r6-k18-` from each filename. Run `bash run-constrained.sh`.
The script regenerates the banks if absent and seals one output per inactive
representative. `AuditInactive.cpp` takes `p` and the raw bank file with base
on stdin and compares exact row sets. Run
`python3 audit-transverse-orbits.py tree/case-6-0.base .` for the separate
orbit-coverage audit. A separate opposite-side replay will be recorded after
the active shards finish.
