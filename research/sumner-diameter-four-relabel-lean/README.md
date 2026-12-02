# Sorting and actual finite relabeling

TournamentDiameterFourRelabel uses Batteries List.Perm.idxBij on the
descending sorted List.ofFn of original bundle sizes. The output is
an equivalence of the original Fin indices, preserving multiplicity
and total demand even through ties. It separately gives an exact
bijection of all crossed vertices, using the induced arm-label map
and the equivalent dependent leaf fibers. Every original required
arc has a required arc preimage after relabeling. Consequently
an actual embedding of the sorted labels is transported to the
original host and original vertex labels.

The independent Relabel file imports only Driver and Batteries.
The short CrossedUnsorted module additionally uses fully_crossed_sorted
from CrossedInduction to state the unconditional arbitrary-order
fully crossed theorem. Separating the modules lets exact transport
be tested independently of sorted induction.

In the installed #271 checkout, copy these modules into
Mathproofs/Combinatorics and run:

    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourRelabel
    lake build Mathproofs.Combinatorics.TournamentDiameterFourCrossedUnsorted

Require successful compilation and the five embedded axiom audits,
all without sorryAx. This source was not kernel-checked locally.
No remote changes or toolchain installations were made.
