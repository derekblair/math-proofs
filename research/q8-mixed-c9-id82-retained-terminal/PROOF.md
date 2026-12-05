# Marker 82, retained overlap-four facet state: ordinary repair index 1 terminal

This is a computer-assisted check for exactly one square-parity state: ID82's
published compatible overlap-four facet in the mixed (8,16), E=41,
weight-16 boundary-12 split-5/7 Q8 slice. The pinned geometric packet is
[PARITY57.md](https://github.com/derekblair/math-proofs/blob/c2d7ca17b5898b35e2c51148c44fdb32244eb444/research/q8-mixed-c9-b12-parity57-and-id82/PARITY57.md).
We fix its second ordinary repair (index 1). Its full literal parity mask
matches the prescribed square-parity state, not merely the number of even
squares. For any proposed square-free 683-edge realization G of this state,
toggling this single fixed repair gives an odd-square graph H. That is
enough for refutation of the state if every necessary terminal is
infeasible; there is no need to exclude the first repair separately. Other
crossing/facet states in marker 82, the larger slice and unrestricted Q8
are not resolved. This is not a Lean proof.

## Exact visible filter

Use the fixed normalized repair, sorted visible vertices, and the gauge
roster from the above pinned terminal-design packet. Both the actual H and
all its cut transforms remain in the odd-square signing class. If a counts
the R-edges missing in H, then |H|=692−2a; the odd-square bound gives a≥5
and all one-star bounds give d≥9−a. The visible degree domains also enforce
fixed known incidences and the original per-parity P(d) budget
3a−14, where P(d)=(d−5)(d−6)/2.

For a repaired missing edge uv, all radial squares with both remaining
spokes present in H must have the fourth edge present too, by odd parity.
At least d(u)+d(v)−7 radial squares have both spokes, so square-freeness
requires d(u)+d(v)≤7+b_uv, where b_uv counts radial squares with at least one
other repair edge and every such other repair edge retained in H. This is the
previously used blocker bound. The C++ computes cofaces from axes; the
independent check constructs all literal cube squares.

For every visible subset C simultaneously, the cut-transformed graph has
m_C = |H| + 8|C| − 2 sum_{i in C} d_i + 2 sum_{uv inside C} (2H_uv−1).
At vertex i, d_{C,i} = d_i + 1_{i in C}(8−2d_i) +
(1−2·1_{i in C}) sum_{j in C, j~i}(1−2H_ij). These identities count exactly
which incident edges toggle. Require m_C ≤682 and, for each bipartition,
sum_{i visible in that parity} P(d_{C,i}) ≤ (2048−3m_C)/2.
For the signed cube adjacency B (missing=+1, retained=−1), B²=8I: diagonal entries are 8, and the two paths of length two between any distinct endpoints cancel by odd square parity. The squared norm of B1 on either parity is thus 8·128=1024. As (B1)_v=8−2d_v and the degree sum on that parity is m_C, expansion gives the stated full parity budget. In particular its nonnegativity proves the odd-square bound m_C≤682. P is nonnegative
for integral degrees, so dropping unseen vertices is necessary. For fixed C
the three tests are sums of one-variable exact costs, enabling finite domain
minima to prune without visiting the loose degree Cartesian product.
No floats, relaxations with rounded tolerances, or unproved exclusions
are used. In the DFS, an option can be pruned only if its cost plus the
independent minimum from each other variable strictly exceeds a row cap.
Every other option is tried. The implementation and independently vectorized
literal/coefficient checker use different branch order.

## Halo and solver

Use the previously audited depth-two generator with its conservative
visible-center-star cuts, unchanged except the prescribed input file.
The selected gauge is real relative Clifford gauge data. The repair
visible graph is connected, so relative reconstruction is unique up to
the common immaterial complement. The full odd-square Gram/degree
identities, blocker, exact touch-square conditions and vertex-cut gains
are necessary, and construction of the finite grouped domain only
removes options under exact bounds. Conditioning on the fixed visible
profile, each actual H supplies a choice in every group. The grouped
solver uses exact row minima/maxima plus finite branching. Model rows
bind their literal bytes in an ordered digest; no actual graph is implied
by any feasible relaxation row. Any cap or feasible case would remain
unresolved, and a state exclusion requires that neither occurred.
See the archived generator and the previous proof of its general necessary
cuts [in the prior terminal packet](https://github.com/derekblair/math-proofs/pull/293).

## Reproduce

Run the standalone `replay.sh` using Node-free Python+numpy, Bash, and
C++20/C++17. Starting from the immutable repair and gauge roster, it
rebuilds the finite visible profiles, checks an independent all-cut
enumerator, validates old literal controls, regenerates bounded halo
models in disjoint fixed ranges, and checks the bounded integer terminals.
The audit rejects a cap or feasible status, missing/duplicate candidates,
or mismatched model hashes. The exact final counters are in the audit log.

## Exact outcome

The independent visible checker agrees set-for-set with all 608 profiles:
128 with a=7, 364 with a=8, 116 with a=9, and zero with a=5 or a=6.
It traverses 7,298 nodes with an independent vectorized coefficient builder
and opposite domain order; the production visible engine traverses 2,231
nodes. All 608 required halo models are emitted, and all 608 solve exact
UNSAT. The total is 731,479 terminal visits, maximum 118,756. No cap
or feasible case remains. Five frozen profile indices ran under the longer
bounded retry. The ordered model digest is
`446c24334e075aed7c48721f131a127426c412bf635677cb5d6b8c0ba0e82c6d`.

The single retained ID82 overlap-four parity state therefore has no
square-free 683-edge realization. The alternative repair was not
needed, and the unsearched suffix of marker 82 was not enumerated.

The universal two-repair relationship is also directly certified in
[REPAIR-EQUIVALENCE.md](REPAIR-EQUIVALENCE.md) and `repair-equivalence.py`:
in the common original cube, the masks differ by the vertex-1 star cut
and have identical coboundaries. Both explicit affine transports of
this same 41-square mask are checked.
