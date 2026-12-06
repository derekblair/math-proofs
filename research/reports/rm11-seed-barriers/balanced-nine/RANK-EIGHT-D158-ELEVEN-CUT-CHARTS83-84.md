# New exact exclusions in charts 83 and 84

Every listed right-three-plane row has eight complete residues.

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- |
| 83 | 79 | 11 | 133,572,847,616 | 1,984,097 | 0 |
| 84 | 88 | 10 | 255,976,162,458 | 1,553 | 0 |

Provenance, sealed-block counts and independent quota counts matched per
residue. Chart 21 residues 21 and 22 passed separate block audits, but
are not a chart exclusion. The current search has at least 123 of 167
exact external exclusions in one branch, not end-to-end Lean proofs.

Replay with `bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-right-three-planes`.

## Experimental mask header

The separate experimental radical-split reader now checks the exact
128 chart spectrum coefficients, dimension, correction count,
(z,h) row ordering, allowed bit width and absence of extra payload.
It reuses the already computed radical-half flag to count the
correction split. The gate is still not enabled in production.
The header prevents accidental chart or k mismatch; it does not
prove that the supplied mask entries were calculated correctly.

Wrong-chart, wrong-count and trailing-payload controls failed before
emitting search records. The valid chart 65 control was byte-identical.
This patch replaces the earlier experimental patch; apply to the
original three-plane source, not the previously patched copy. The new
file starts with 'split-masks-v1 7 K', followed by the full signed chart
spectrum and then the ordered masks.
