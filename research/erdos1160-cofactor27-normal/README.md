# Cofactor 27: the normal odd Sylow branch

For groups of order `27·2^a`, this packet counts the branch where the odd Sylow subgroup of `G/O₂(G)` is normal. The bound holds for every `a ≥ 0` against the next dyadic order `2^(a+5)` and explicitly reserves shared capacity for the exceptional affine quotient branches. **It does not prove the full cofactor-27 comparison.**

[Proof](proof.md). All five groups of odd order 27 are included. The small bridges use the exact signature-subgroup and moving-multiplicity counts; the two finite bridges cover 7–35 and 36–447 (441 total rows; minimum margins 20 and 14 outward bits). A published catalogue covers 0–6. The analytic proof covers 448 onward. `bash replay.sh` reproduces the exact arithmetic, including the two finite bridges and the analytic enclosure. An independent fresh replay passed.

The exceptional quotient branches remain open. The comparison and arithmetic are not formalized in Lean. This is part of the [prime and prime-power program](../erdos1160-prime-cubes-ge5/README.md).
