# The rank-five seven-cut at centered weight 68 needs at least 18 corrections

In the [23-point, distance-158 minimum-seven branch](RANK-EIGHT-D158-TWENTY-THREE-POINT-MINIMUM-MUST-BE-SEVEN.md) of Lou–Xu–Wang Open Problem 1, a rank-five seven-point minimum cut with centered weight 68 cannot have 16 corrections. This is an exact finite exclusion, not a Lean proof or a resolution of the conjecture.

The [phase-budget table](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-CUT-PHASE-BUDGET.md) and [two-support exclusion](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-AT-LEAST-FOURTEEN.md) leave four or six corrections on the Walsh-support half at k=16. There are six normalized signed short charts of weight 68. All are checked directly, without assuming their equivalence.

Center the Walsh peak 52. Its scalar palette forces signed total 14 and negative peak phase, so there is exactly one negatively aligned correction in total. The ordinary-half capacity at distance 158 is at least four times the loss p. The number q of actual corrections on zero centered cells is at most p≤4; we enumerate all five q. The peak mate fixes the admissible sign ledger for the two halves. For every allowed radical, half, support count and q split, enumerate signed support occupancies, using only symmetries that preserve the centered row and the radical.

The two low scalar palettes specify the ordinary Walsh column. Invert its integral projections and retain actual signed counts at each low label, including opposite-sign pairs that cancel on projection. Normalize high coordinates by affine shears and then test the full scalar transform, phase rank and signs. Across 120 chart/count scopes the exact replay gives 6,952 projected rows and 187,800 complete high lifts. There are 19,564 rank-six phases and **zero** signed pins.

Decode and unpack the [exact replay](w136-m23-min7-r5-u68-k16-2355.tar.gz.b64), then run `bash replay.sh` with Python 3 and C++20. The 18- and 20-correction cases remain open here.
