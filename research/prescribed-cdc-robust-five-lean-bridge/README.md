# Lean bridges for the five-mark proof

This adds two verified modules to the
[computer-assisted five-mark argument](../prescribed-cdc-robust-five/PROOF.md).

- **PhysicalBridge.lean:** uses separate occurrence vertices for a
  supplied glued pair of rooted trees, with a literal list of physical
  edges and named cycle witnesses (injective cyclic orders made of
  actual listed edges). Each mark-consistent physical cut has exactly
  the cardinality computed by the relational tree predicate. A
  cyclic cut floor therefore gives robust terminal cuts. The
  zero-flux relation is equivalent to a single nowhere-zero edge
  assignment on the glued tree, including its single common stem,
  with local balance and conservation at each contracted mark.
- **EnvelopeBridge.lean:** formalizes the all-depth dominant-cut
  induction and why a robust pair must pass the relaxed cut bound,
  without treating different cut maxima as jointly realizable.
  Leaf and transition coverage of the external table remain explicit
  hypotheses. No data-values validation is imported as an axiom.

Neither module extracts the supplied tree presentation automatically
from an arbitrary graph. It does not formalize the external finite
census, palette normal form at the packed bit level, or the cited
5-cycle double cover lifting theorem. The abstract solver remains
an explicit premise in the physical bridge.

From the repository root, run:

    lake env bash research/prescribed-cdc-robust-five-lean-bridge/replay.sh

The output is an ordinary Lean kernel replay and axiom audit.
