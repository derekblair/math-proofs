# Chart 40 excluded at ten corrections

Walsh weight 94, eight complete phase-table residues:
264,225,946,102 ordered budget pairs, no mean test or survivor.
All eight input and block audits passed. There are now 52 of
167 exact external exclusions. The original problem remains open.

Run: bash run-sharded-durable.sh 40 10 94 8 m31-phase-table
Audit: python3 audit-shards.py 40 10 8 m31-phase-table

## Experimental right count representation

The existing recursion keeps an exact count-class mask for each count
from zero to six on the right. The alternative keeps three Boolean
planes, adding a disagreement by two carry masks. The old masks are
reconstructed only for right leaves with pairs that reach the full
scalar check. This does not add any new pruning assumption.

Min11RightPlanes proves exact right-prefix counts for length at most
six, and equivalence of class masks and equality of decoded counts,
pointwise. Lean 4.34.1 trust zero, warnings-as-errors passed;
exact_prefix uses only propext and Quot.sound and class_iff uses
no axioms. Independent Python checks covered all 64 homogeneous
six-step Boolean inputs and 2,400 full-width packed sequences across
every prefix and count class. The C++ variant compiles; native
full-replay differential and timing are pending. It did not produce
the chart 40 result. This is not a complexity or full proof claim.
