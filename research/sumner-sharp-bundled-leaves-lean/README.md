# Lean-verified exact threshold for bundled satellite leaves

The n=1+d+r+s vertex source has a hub with d incoming leaves,
r outgoing children, and s extra incoming leaves distributed
arbitrarily among those children. The total includes multiplicities
and an arbitrary finite child type, including children with no bundle.

- **Exact threshold 2n−2s−3** if s≥1, d,r≥2s−1 and d≥2.
  The upper theorem returns an injective arc-preserving map in any
  tournament on at least that many vertices. The lower theorem
  constructs the join of two odd regular tournaments on one fewer
  vertex and shows no such map exists.
- **Upper bound 2n−s−3** if s≥1, r≥s and d≥2s−1.
- The lower obstruction alone works for all d,r≥1, with arbitrary
  s. It is not claimed to match the upper bound outside the stated
  exact range.

These are theorems for a restricted family, not a full Sumner solution
or a literature priority claim. A [separate written proof](../sumner-sharp-leaf-rich-hub-branches/PROOF.md)
covers arbitrary-depth branches under stronger parameter restrictions;
that extension is not certified by these Lean files.

## Replay

Use Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
Put this directory and the dependency lib/lean paths in LEAN_PATH.
Run inside the source directory:

    for m in MixedStar OneSatellite TwoSatellites BundledSatellites BundledObstruction; do
      lean -o "$m.olean" "$m.lean" || exit
    done
    lean Audit.lean
    lean LowerAudit.lean

Verify source with `sha256sum -c SOURCE.sha256`. The paired COLD logs
record actual fresh compilation and independent import audits. Only
`propext`, `Classical.choice` and `Quot.sound` are reported for the
main results, not `sorryAx`. Upper compile reports four unused-section
variable warnings; lower compile reports none.
