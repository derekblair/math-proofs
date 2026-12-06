# Chart 28 excluded at twelve corrections

Walsh weight 76, all eight left-XOR residues: 12,897,426,539 ordered
budget pairs, 5,336 physical mean tests, zero survivors. Independent
audit of all input hashes and sealed replay blocks passed. This moves
the rank-eight minimum-eleven branch to 38 of 167 exact external
exclusions. This is not an end-to-end Lean certificate.

Run: bash run-sharded-durable.sh 28 12 76 8 m31-phase-table
Audit: python3 audit-shards.py 28 12 8 m31-phase-table

## Chart 29 at eleven corrections

Walsh weight 91, eight independently audited residues:
63,634,592,676 ordered budget pairs, no mean tests and no survivor.
The combined total is now 39 of 167 external exclusions.

Run: bash run-sharded-durable.sh 29 11 91 8 m31-phase-table
Audit: python3 audit-shards.py 29 11 8 m31-phase-table
