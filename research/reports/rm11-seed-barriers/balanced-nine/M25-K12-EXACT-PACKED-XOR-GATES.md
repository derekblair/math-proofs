# Exact packed Walsh and XOR gates for the count-twelve search

For a left or right support prefix, precompute at each suffix position the
set of XOR residues attainable at each exact residual cardinality and
zero-site quota. Each term is the union of skipping the next site with
taking it and XOR-permuting the appropriate predecessor. A missing
residue means that no continuation of that branch can satisfy the join.
For the exact right quota, intersect only with left buckets having an
earlier compatible left half at a quota allowed by the full mask.
All of these tests are necessary; the join still checks every retained row.

The optional packed full-palette guard adds two three-plane disagreement
counts with ripple carries. The four output planes encode the exact
integer count for each of 128 Walsh positions; check the thirteen value
masks against the original palette tables. Audit mode compares this
test with the original nested bucket test at every candidate that
reaches it. The q=0 and q=1 controls made 1,283,187 and 8,510,570
such comparisons. All 4,855 and 22,445 emitted rows were byte-identical,
with and without the combined gates, on residue 0 of 128.

Recorded single-control elapsed times for original versus combined
flags: 4.363 versus 2.519 seconds at q=0, and 36.395 versus 21.330
seconds at q=1. These are implementation measurements for this
fixed workload, not a complexity improvement or a fastest-known claim.

Use the existing k12 replay setup and the baseline q=0 and q=1
residue-0/128 outputs. Compile `M25SmallCountExactGates.cpp` like
the baseline program, and run `bash run-k12-gate-controls.sh 0 1`.
The q=1 sixteen-residue driver is staged; its full run was not yet verified
at the time of this note.

To create the baseline inputs from the existing executable:

```sh
for q in 0 1; do
  mkdir -p k12-q$q-pilot
  PHASE_PREFIX=1 ORBIT_MASKS=1 PHASE_TABLE=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 \
    ./M25SmallCountPacked 6 12 18 0 128 "$((1<<q))" < tree/case-6-0.base > k12-q$q-pilot/residue-0.tsv
done
```
