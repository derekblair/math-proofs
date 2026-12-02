# Actual diameter-four midpoint and arbitrary-label tree encoder

Two independent layers, no assumed center.
1. TournamentDiameterFourMidpoint proves that each tree with ordinary
   finite diameter at most 4 has an actual center at distance at most
   2 from all original vertices. The proof uses unique shortest walks to
   show a unique decreasing neighbor; a genuine three- or four-edge
   shortest path then supplies its midpoint.
2. TournamentDiameterFourEncoding proves that a finite tree with this
   radius-two certificate really is a centered star of internal arms
   and genuine degree-one original leaves. It rules out shortcuts using
   unique tree paths, constructs the leaf-parent function, and proves
   that every noncenter core arm has an original leaf. For an actual
   orientation it then defines every signed leaf bundle by its actual
   finite fiber, gives a dependent WingVertex equivalence with the
   original labels, proves every arc in both directions, and proves
   the exact original order from core and signed bundle sizes.

The combined classification uses a genuine Mathlib SimpleGraph.IsTree
and its natural-valued finite diameter. Its orientation hypotheses are
exactly that an adjacency is the disjunction of the two directed arcs
and that they are mutually exclusive. No rooted decomposition is
assumed. It distinguishes pure core directions, at least one aligned
leaf, or strictly positive fully-crossed arm bundles and no central
original leaves. There is an explicit theorem to transport any
generated wing embedding back onto the arbitrary original labels.

Remaining integration: use the arc equivalence and leaf cardinalities
to route the classified signed layouts through the signed-star and
fully-crossed theorems, and complete actual median-window core/pool
geometry for the pure/arbitrary-sign and mixed aligned cases. No
unconditional Lean diameter-four host embedding is claimed here.

In the installed #271 Lake checkout, add both modules under
Mathproofs/Combinatorics and run:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourMidpoint
    lake build Mathproofs.Combinatorics.TournamentDiameterFourEncoding

Require successful compilation and ten built-in axiom audits, no
sorryAx.
