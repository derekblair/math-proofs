# Size-nine affine atlas: kernel-checked orbit normalization

This packet formalizes the parameter enumeration of PR #155's
order-two/image-nine atlas, not its signed tapes, lattice node semantics,
group-to-graph bridge, or complete graph theorem. It uses the
[published independent verifier](https://github.com/derekblair/math-proofs/blob/refs/pull/155/head/research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/long-marked-reduction/order-two-partial/image-nine/verify.py),
whose generator is excerpted with attribution in check-published.py to
compare all indexed labels, not only totals.

## Scope

Group elements are numbered by their residue (cyclic) or by 3a+b
(elementary). Automorphism candidates are scalar residues 0,...,8
or codes 27a+9b+3c+d for the row-major matrix entries.
Linear.lean proves that every additive self-map of the explicit models
fixing zero is encoded by the images of its additive generators.
ActionLaws.lean checks that the encoded maps are additive and that the
excluded scalar/matrix code is pointwise additive inverse.
Coverage.lean proves that candidate permutation legality is precisely
injectivity. Since these are self-maps of nine points, injectivity
means permutation.

Model.lean proves ImageNine.normalizeAdditive: every injective additive
self-map of either group model, except minus identity, and every unequal
ordered pair have witnesses in the literal list. The first witness is
an invertible conjugator on all nine points; the second commutes with
the normalized map and sends the first witness's images of the pair to
the stored pair. These maps are additive by the separate checked
action law. Canonical.lean checks that the representative action and
each representative pair are lexicographically minimal for their
respective orbits. Ranging over all maps commuting on the generators
is safe: it is a superset of genuine centralizers. Literal no-duplicate
and exact size results are checked in Orbits.lean. The kernel counts 6
cyclic or 48 elementary invertible maps and respectively 70 or 80
retained ordered-pair charts; the latter proofs need no axioms.

Indexed cyclic code/count: (1,14) (2,14) (4,14) (5,14) (7,14).
Indexed elementary code/count: (12,21) (13,9) (14,9) (15,9) (16,14)
(17,14) (28,4). check-published.py verifies that the full ordered
representative lists match the published coordinate/matrix replay.
The independently written generator enumerates actual permutations and
matches on their evaluation at all nine points rather than using matrix
inversion. Python proposes certificates; the Lean coverage checks them.

### Exclusions requiring the separate graph proof

The classifier takes the explicit cyclic or elementary group model.
The external fact that a finite abelian group of order nine is isomorphic
to one of these models, and the identification of the actual action
with the nine-element restriction, are not formalized here.
For the displacement image J=(T−I)F, write M=T restricted to J,
i=(T−I)a, j=(T−I)b. When i=j the two local affine maps commute, so the
atlas excludes that branch; the previous two-slit commuting argument
is separate. When M=−I, (T²−I)F=(T+I)J=0, and if i≠j the published
signed-slit argument discharges this branch. Both exclusions are only
inputs at this finite endpoint, not new graph theorems. The 150 chart
node proofs and assembly with actual ambient actions are separate.

## Replay

Run LEAN_BIN=/path/to/lean ./replay.sh with Lean 4.27.0 and Python 3.
It builds from clean source in a temporary directory and checks that
regenerating the literal tables is deterministic. There is no Mathlib,
native decision axiom, external solver, or repository dependency.
