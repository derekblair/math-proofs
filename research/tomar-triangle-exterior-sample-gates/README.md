# Matched-line gate controls on ten literal triangle exteriors

[The exact-cover front end](../tomar-triangle-exterior-exact-cover/PROOF.md)
found ten complete exteriors in a 16-seed sample. For each such fixed
exterior, check every allowed pair of interior choices for the two
orientations of each matched line. Each relevant plane has 48 interior
choices. The computation reconstructs all nine groups of nine tangent
triples for each orientation and tests the full exact cover by nine
disjoint orthogonal resolution classes.

For all ten fixed exteriors all six binary relations are empty. Even
each individual oriented condition has no passing pair of interior
choices in these examples, so none can be extended to an actual
plane under these necessary conditions. This excludes only the ten
literal exteriors, not their parent two-zero seeds or other
exteriors from those seeds. The six budget-limited seeds remain
unresolved; the remaining 112,188 seeds were not searched here.

As a positive control the independent Python generator builds
PG(3,3) by projectivizing F₃⁴, selects the four coordinate planes,
and extracts its exterior directly. The same JavaScript gate path
then gives two accepted tuples on each binary relation in both
orientations and exactly one consistent four-plane interior, as in
the earlier fixed-exterior control. This verifies that the gate is
not rejecting every input by construction. PG(3,3) passing this
particular gate does not make it an order-12 candidate.

Run `bash research/tomar-triangle-exterior-sample-gates/replay.sh`
from the repository root. The computation is exact JavaScript with
literal controls, not an end-to-end Lean argument or a cap-three
result.
