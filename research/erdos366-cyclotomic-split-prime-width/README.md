# Prime valuations beside fourth and fifth powers

The squarefree kernel here means the product of primes with **odd** valuation, not the radical and not the cube-free defect used elsewhere. The [fourth-power theorem](fourth/PROOF.md) and [fifth-power theorem](fifth/PROOF.md) constrain the lower squarefree kernel whenever a candidate for the original Erdős #366 has an upper term which is a fourth or fifth power. The successor need not be a cube. The proofs also give restrictions for higher powers divisible by 4 or 5, with distinct cyclotomic orders, and signed neighbor results that do not assume fullness. These are restricted statements, not a resolution of #366, and not Lean-verified. No priority claim.

With Python 3, run:
```sh
set -euo pipefail
sha256sum -c SOURCE.sha256
for n in fourth fifth; do
  (cd "$n"; python3 "erdos366-$n-power-split-control.py" | diff -u REPLAY.log -)
done
```
The finite checks illustrate the written global arguments; the fifth-power descent does not assume BSD or an elliptic-curve database.
