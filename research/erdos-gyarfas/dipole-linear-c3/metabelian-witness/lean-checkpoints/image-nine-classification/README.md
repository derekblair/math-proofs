# Nine-element abelian groups to size-nine atlas coordinates

Classification.lean proves NineAbelian.card_nine_classification:
for any Mathlib AddCommGroup G with Nat.card G = 9, either
G is additively equivalent to ZMod 9 or to ZMod 3 × ZMod 3.
Finiteness comes from the nonzero Nat.card; no independent
Fintype instance is assumed. The cyclic branch specializes
Mathlib's cyclic isomorphism. The noncyclic branch uses Mathlib's
prime-square exponent dichotomy at 3, chooses a nonzero element a
of order 3, and a b outside its cardinality-three span. The map
from ZMod 3 × ZMod 3 adding these two scalar multiples is injective:
if a relation has nonzero coefficient on b, then b or −b is in
the span of a, impossible; then the coefficient on a must also
vanish. Equal cardinalities give bijectivity.

CoordinateBridge.lean builds atlas encodings from the Mathlib
models and verifies that residue/digit addition matches the old
Init-only chart predicates. Its normalization theorem transports
a given actual additive automorphism and ordered unequal pair to
the exact 150-row atlas, excluding only the minus-identity and
equal-pair cases already handled separately in the written graph
proof. It does not establish the signed-slit arguments, the
symbolic chart witnesses, or any end-to-end cycle theorem.

ImageRestriction.lean specializes this further to the actual range of
the displacement map T−I for any ambient additive automorphism T:
it constructs T’s restricted additive equivalence, proves every
displacement coordinate is attained by some starting fiber element,
and directly normalizes N(a),N(b) when the image has cardinal nine.
The two exclusion identities themselves are checked as well:
equal displacements mean the two affine maps commute; minus
identity on the displacement image gives T squared equal to I
on the whole ambient group. Turning either fact into a simple
dyadic cycle belongs to the separate signed/commuting graph proof.

The atlas source copies under atlas/ are verbatim dependencies from
the independently verified image-nine orbit-normalization packet,
not re-generated or changed algebra. Lean consumes their previously
validated exact ordered list. The two new files use Mathlib pinned
to a3a10db0e9d66acbebf76c5e6a135066525ac900 (Lean 4.27.0).
Run ./replay.sh /path/to/that/mathlib4 with the pinned Lean and lake
on PATH and the normal cached modules for
Mathlib.GroupTheory.SpecificGroups.Cyclic and Mathlib.Tactic.Abel installed.

`AtlasAddEquiv.lean` constructs the genuine Mathlib additive
equivalence obtained from the two checked finite basis changes.
The final theorem returns the normalized automorphism action and
both marked displacement points in one of the actual typed models
ZMod 9 or ZMod 3 × ZMod 3. This does not yet assemble all graphs
from the resulting atlas data.
