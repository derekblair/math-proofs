# Chart 28 excluded at ten corrections

Walsh weight 76, phase-table enumerator, eight left-XOR residues:
28,784,585,110 ordered budget pairs, no mean test and no survivor.
An independent audit checked the sealed inputs and terminal blocks.
This brings the total to 37 of 167 exact external exclusions. The
twelve-correction run was still incomplete at this checkpoint.
The exclusions are not Lean-certified.

Run: bash run-sharded-durable.sh 28 10 76 8 m31-phase-table
Audit: python3 audit-shards.py 28 10 8 m31-phase-table
