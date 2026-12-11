# Rank-four seven-point cuts cannot have centered weight 80 at distance 158

In the [23-point, distance-158 minimum-seven branch](RANK-EIGHT-D158-TWENTY-THREE-POINT-MINIMUM-MUST-BE-SEVEN.md) of Lou–Xu–Wang Open Problem 1, a rank-four seven-point minimum cut cannot have centered weight 80. In particular, only centered weight 56 remains at rank four. This is an exact finite exclusion, not a Lean proof or a solution of the conjecture.

The [phase-budget census](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-CUT-PHASE-BUDGET.md) leaves only 20 corrections, six on phase support, with an interior radical. All 20 corrections must then occupy nonzero centered cells with the matching sign. To enumerate normalized signed rows, fix the five affine-basis signs and range over both signed extra labels. Exactly 115 resulting rows have centered weight 80.

Center each signed Walsh peak and let U and V denote the support and ordinary Walsh columns. At the peak, impose the scalar palette and the paired scalar palette at its radical mate, using the actual signs and the ordinary zero-cell capacity. The 220 surviving peak/radical charts all have peak −48, six negative corrections on support, and nine negative and five positive corrections on the ordinary half.

For each chart enumerate the six signed low support positions by their multiplicities and XOR. At the eight low-frequency pairs, the two scalar palettes specify the admissible ordinary Walsh values; these are multiples of four. A proposed vector must invert integrally to ordinary counts with total mass fourteen, the prescribed nonzero-cell signs, correct half, and ordinary XOR zero. No projected pair survives this check, so no high-coordinate search is needed.

The two standalone exact scripts are [peak and capacity](w136-m23-min7-r4-u80-k20-peak-2353.py) and [integral low replay](w136-m23-min7-r4-u80-k20-low-2354.py). Run them in that order in one directory; the first writes the input for the second. The latter prints `terminal 220 {}`, meaning no surviving low palette menu or row.
