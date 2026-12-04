# Conditional one-pair reduction for eleven flips

**Audit correction (Dec 4):** The earlier opposite-mean replay used the wrong opposite centered weight for a total other than fifteen flips. The correct sum of the two centered weights is `128 + totalFlips − 3p`. Affected mean-based exclusions below have been withdrawn pending corrected replay. Local tests, correlation-only exclusions, and the affine-code arguments do not use that mistaken energy input. The fifteen-flip calculations are unchanged.

The earlier exclusion of all nine-site directions with at most two pairs is not established. Therefore the conclusion that a ten- or eleven-site direction must have at most one pair is also not established. The size-ten and size-eleven low-count results whose opposite means used the wrong energy are withdrawn pending replay.

The residual-code statement is valid **conditional on** excluding nine-site directions with at most two pairs. If all nine-site directions require at least three pairs and every ten- or eleven-site direction at least two, their pair budget forces at most 27 short directions. The integer residual certificate verifies a minimum weighted pair cost of 61 on the admissible short shelf, exceeding the total of 55. The unconditional two-way reduction and the signed template banks remain verified in their separate reports.

```bash
python3 exploratory/rank-eight-d160-w11-residual-pair-cap.py
```
