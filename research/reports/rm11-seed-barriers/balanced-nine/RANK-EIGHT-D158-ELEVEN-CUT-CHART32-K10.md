# Chart 32 excluded at ten corrections

Walsh weight 94. All eight phase-table residues completed:
339,644,708,674 ordered budget pairs, no mean tests and no survivor.
Independent provenance and sealed replay checks passed. This brings
the rank-eight minimum-eleven branch to 44 of 167 exact external
exclusions, not Lean certificates.

Run: bash run-sharded-durable.sh 32 10 94 8 m31-phase-table
Audit: python3 audit-shards.py 32 10 8 m31-phase-table

## Cross-residue overlap control

Exact pin records did not repeat across residues in complete charts
30 and 31, or in the first three residues of chart 21 (1,341,821
records there). This rejects literal cross-residue pin deduplication
as an obvious optimization on those samples. It does not show that
different pins cannot be related by a symmetry or replayed under
multiple budgets.
