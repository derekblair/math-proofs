# Pure-center signed radius-two tournament embedding (Lean stage)

Add TournamentDiameterFourPureCore.lean to lean/Mathproofs/Combinatorics.
It imports the existing AlignedLeaves and the stable Fin sum equivalence.
Run lake build Mathproofs.Combinatorics.TournamentDiameterFourPureCore
from the Lean project, then lake env lean Mathproofs/Combinatorics/TournamentDiameterFourPureCore.lean.
Require the five exact #print axioms declarations to use only standard axioms.
Verification is by the pinned CI run; these files do not assert the general diameter-four theorem.

The median pools use distinct deadline-constrained ranks, not a sorted list:
when an arm is at offset p, every label rank j < floor(p/2) has deadline
2j+1 < p and therefore lies strictly before the arm. Removing occupied
core images from its actual suffix costs at most b-floor(p/2)-1 seats.
The incoming exterior pool is bounded by I-i for arm rank i; center receives
full I,O. Arms with positive incoming demand use first s ranks, others
use remaining ranks. Both signed leaf assignments are actual disjoint
finite selections, assembled with AttachmentWitness. The opposite result
swaps directions and leaf constructors. Outgoing bundle sizes are arbitrary,
including center, for pure out; vice versa for pure in. A generic finite
positive support ordering (from arbitrary source labels) can be adapted
to Fin s ⊕ Fin t independently; host proof does not assume any placement.

Optional second stage: TournamentDiameterFourPureOriginalLabels.lean reindexes
arbitrary original finite-tree arms into positive/zero support, composes the
exact dependent signed layout equivalence, and exports the pure-center theorem
with only original graph/arc/radius premises and budget 2|V|-2. It requires
OriginalLabels to expose its existing generic `layoutMap`, `layoutMap_exact`,
and `layout_order` (remove `private`, no theorem changes). Build that stage
after both dependencies and audit its three declarations.
