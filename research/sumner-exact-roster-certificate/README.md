# Exact signed-tree roster certificate adapter (Lean)

Given literal packed rows at order n, coverage and embedding acceptance are
independent proof obligations. Coverage uses the exact semantic quotient by
unrooted directed isomorphism and global reversal. An accepted row must
provide an embedding into every labeled tournament of order m. The adapter
delivers an embedding of every actual n-vertex finite Mathlib oriented tree
into every m-vertex tournament, regardless of the vertex types used. For a
reversed match it applies the row to the reverse host and transports the map
back; this is why checking only one arbitrary host would be insufficient.

The executable reference has two independent Boolean checks. Coverage
compares every member of the verified rooted roster to a decoded row using
concrete vertex bijections preserving arcs, optionally after reversal.
Embedding acceptance decodes each row, then checks an explicit injective
arc-preserving map exists for every assignment of independent upper-triangle
tournament bits. Holding only upper-triangle bits is complete for arbitrary
tournaments, which is separately proved. Both checks reject bad decodes as
appropriate; no native execution is trusted in the example.

The order-three case uses just two literal packed rows (236 and 248, a
directed out-star and a directed path). It certifies all seven normalized
rooted realizations and all 64 labeled four-vertex tournaments by ordinary
kernel reduction. Neither the reference exhaustive checker nor that example
runs the production order-14 enumeration. No count or embedding receipt of
the optimized order-14/25 pipeline is assumed. That pipeline may reuse the
abstract adapter by supplying independent proofs of semantic coverage and
its per-row universal embedding premise, without using the small reference
checker as an execution model. The order-14 adapter allows heterogeneous
certified row host sizes up to 26 and widens each by induced restriction.
The peeled-key adapter proves the precise mathematical leaf-peeling key
decodes at the declared order to a representative of the same orbit. If
every complete rooted term’s peeled key is present, the table is sufficient.
No claim is made that the optimized external generator computes that image.

Pinned environment: Lean 4.27 Mathlib toolchain used with the previous signed
root grammar and roster package. Set LEAN to the executable and LEAN_PATH to
the pinned Mathlib and package object paths, then run ./replay.sh. Source
hashes and exact stdout are verified; there are no sorry or native_decide
axioms in the audited theorems.
