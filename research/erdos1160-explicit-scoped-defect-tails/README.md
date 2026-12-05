# Explicit analytic coverage of several group-count defect ranges

[Proof](PROOF.md) and [finite scalar bridge](bridge/proof.md) for simultaneous comparison of selected groups of order $3\cdot2^a$ with the class-two dyadic target. The groups of linear moving defect and the fixed defect-four and defect-six families fit together with the previously funded marked types from $a\ge232$; the same range includes fixed defect eight from $a\ge631$. A separate quantitative result covers all defects $2\le r\le a^{1/4}$ together with the high range for $a\ge16,384$. Here $4^r$ is the fixed-subgroup index.

These are partial regimes, not a whole-exponent cutoff: the intermediate growing range remains uncovered by this argument. The proofs build on the [faithful-core estimate](../erdos1160-high-defect-quarter/README.md) and the [degree-64 chart bound](../erdos1160-near-dyadic-full-42/README.md).

Run `sh run-cold-check.sh` with Python 3. The code checks the exact rational arithmetic for the analytic thresholds and every row of the finite scalar bridge. No Lean or priority claim.
