# Quota-five join: reusable right postings

The three-plus-four join uses a static signed base. As on the left,
the Walsh disagreement counts of all possible right four-sets
are independent of the fixed signed zero support. At a queried
frequency, the allowable right counts are those for which some left
count can pass the residual signed palette. Index each of the
five exact right counts by a bitset and intersect the necessary
masks on up to eight selected frequencies before visiting a right
row. Recheck the original left postings and every original
criterion for any row that survives. This shortcut cannot delete
a feasible pair; it does not change the exact local predicate.

The baseline and posting variants produced byte-identical output
on 425 stratified signed zero patterns, including all 176 signed
pins. SHA-256 of both exact outputs:
`0c624ec64946688b37edd393a0ff436ae8cf888df1c369d912f5164548e98fa9`.
The corresponding elapsed times in these sequential runs were
8.801 and 4.988 seconds, including construction of the shared
index. These are finite-workload measurements, not a complexity
claim. The quota-five atlas search is still running.

The attached control IDs reproduce the comparison. Compile both
C++ sources and pass base, audited rank table, q=5 atlas, control
IDs, movable pool limit 0, and quota 5. Set `RIGHT_PREPOST=1`
for the posting variant. The full driver uses the posting variant
and runs all 22,752 atlas patterns, without depending on pruning by
the earlier direction/moment screen.
