# Thirteen-flip full-rank count-ten replay withdrawn pending correction

**Audit correction (Dec 4):** The earlier opposite-mean replay used the wrong opposite centered weight for a total other than fifteen flips. The correct sum of the two centered weights is `128 + totalFlips − 3p`. Affected mean-based exclusions below have been withdrawn pending corrected replay. Local tests, correlation-only exclusions, and the affine-code arguments do not use that mistaken energy input. The fifteen-flip calculations are unchanged.

The deficient-rank ten-correction exclusion remains in force because its verifier did not use the faulty energy test. The full-rank scalar templates and their search partitions remain valid. For the weight-84 full-rank cases, the earlier zero opposite-mean count does not establish an exclusion. The weight-72 zero-scalar result and the weight-90 zero-correlation result do not depend on the faulty input. The overall cap remains 160.
