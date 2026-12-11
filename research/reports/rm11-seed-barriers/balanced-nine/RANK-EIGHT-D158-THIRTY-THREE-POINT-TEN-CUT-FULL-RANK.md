# A 33-point ten-cut must have full short affine rank

For a ten-cut in the 33-point, weight-136, rank-eight distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), the short side has affine rank seven. The [preceding rank bound](RANK-EIGHT-D158-THIRTY-THREE-POINT-TEN-CUT-RANK-AT-LEAST-SIX.md) excludes rank five and lower. The exact calculation here excludes rank six.

The 234,080 normalized rank-six signed presentations reduce, after scalar and joint moments, to 97 live histograms and 37 signed relation classes. The [local six-correction obstruction](RANK-EIGHT-D158-SIX-CORRECTION-RANK-OBSTRUCTION.md) leaves only eight or ten local corrections. At eight, the [deficient phase geometry](RANK-EIGHT-D158-EIGHT-CORRECTION-RANK-SIX-EXCEPTION.md) forces centered lifted weight 4 mod 8 and allows only ordinary corrections outside the phase-support half. The two classes with the required weight both have weight 68. Normalize the transverse radical by a shear and period translation, retain the entire lower-half exact join, and check the actual signed scalar values and pins. Neither class produces a signed pin.

At ten corrections the entire correction budget is used locally. Exact signed masses, XORs, joint moment occupancy and the actual ambient-size capacity for each radical remove 21 of the 37 classes. In the remaining 16, enumerate the smaller-half subsets, solve the paired Walsh domains on the other half, and recheck rank and every signed pin. There are **1,042** opposite orbit rows, each with one test. None survives at ambient size 33 and minimum cut ten.

See the [terminal audit](w136-m33-min10-r6-0552-terminal.log). Concatenate the numbered base64 source parts, decode and unpack (compressed SHA-256 `7cc1b1ed166ef48397ebb09e2384f79672ecfa9f9de367e75b15ec54f346dfc9`), then run `bash replay.sh`. The original staged calculation completed; a fresh combined replay is in progress. The full-rank ten-cut and the original conjecture remain open. There is no Lean verification or priority claim.

Separately, the fresh replay of the [33-point eleven-cut rank restriction](RANK-EIGHT-D158-THIRTY-THREE-POINT-ELEVEN-CUT-FULL-RANK.md) reproduced all [3,055 checks](w136-m33-min11-r6-0542-fresh.log).

**Replay addendum:** The fresh source-only run reproduced the [rank-six terminal counts](w136-m33-min10-r6-0552-fresh.log), with all 1,042 opposite means rejected.
