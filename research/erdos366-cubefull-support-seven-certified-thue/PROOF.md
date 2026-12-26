# Consecutive 3-full pairs with no cube-free defect prime beyond 17

**Theorem.** No two consecutive integers greater than one are both 3-full if the cube-free parts of the integers use only primes in {2,3,5,7,11,13,17}. There is no bound on the sizes of the integers or on the primes in their cube parts. This extends the magnitude-unbounded defect-support result to seven primes for the [consecutive 3-full variant of Erdős #366](https://www.erdosproblems.com/366), not the primary mixed question. The unrestricted 3-full variant also stays open.

## Reduction

Write the endpoints as q a³ and r b³, with q,r positive cube-free, gcd(q,r)=1, and a,b positive. They are 3-full exactly when rad(q) divides a and rad(r) divides b. Their difference is ±1. Interchanging endpoints loses no case, and testing congruences for difference +1 also represents −1 by negating both cube variables.

Each prime in the seven-element set has exactly five coefficient placements: absent, exponent one or two in q, or exponent one or two in r. Up to interchanging q and r the exact total is (5⁷+1)/2 = 39,063. The script enumerates all cases independently by product digits and iterative multiplication. Its disjoint decision ledger is:
- 7,813 cases without 17, covered by the [six-prime theorem](../erdos366-cubefull-support-six-certified-thue/PROOF.md).
- 408 cases below the [positive Mordell thresholds](../erdos366-mordell-small-cube-free-kernels/PROOF.md).
- 425 cases from the signed negative-Mordell cube theorem in that same proof. Here q=1 and no prime other than 7 congruent to 1 mod 3 actually divides r.
- 27,758 cases excluded by exact congruences on q rad(q)³ x³ − r rad(r)³ y³ = 1. The two implementations use exact residue sets and rotated bit signatures, respectively, with matching elimination digests.
- 2,659 residual cases, handled below.

For a residual orientation set d=∏{p : p² exactly divides r}, then D0=q r²/d³ is cube-free and greater than one. With X=(r/d)b and Y=a the equation becomes X³−D0Y³=±r²/d³. Conversely require both X and Y positive, recover b=dX/r integrally, and test rad(r)|b, rad(q)|Y. Either orientation is equivalent when both signs are tested; the census canonically picks one per residual row and groups equal D0. The only possible rational root of X³−D0 would require D0 to be an integer cube, so all field inputs are irreducible.

## Complete computation

The 2,659 coefficient cases use 668 distinct cubic polynomial inputs and 5,318 signed equations. Deterministic sorted-field-index modulo 16 partitions the work. Official PARI/GP 2.17.4 with `thueinit(P,1)` solved every equation. The [PARI manual](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html) gives the unconditional meaning of this flag. A separate exact-integer verifier reconstructs the complete roster with the alternative census, verifies exact field/case tags, equation solutions, opposite-sign correspondence, each recovery test, shard end markers and EOF. It checked 1,956 signed equation points, of which 19 are positive model points, and found zero 3-full pairs. All 16 runs finished successfully; the retained stderr contains one routine maximum-stack notice from each solver process and no errors. Completeness of returned points relies on the solver, not an end-to-end Lean proof; no priority claim.

## Reproduction

With official PARI/GP 2.17.4 and Python 3, in Bash:
```sh
set -euo pipefail
sha256sum -c SOURCE.sha256
python3 family-thue.py census --family support7 | diff -u CENSUS.log -
for i in {0..15}; do
  python3 family-thue.py gp --family support7 --shard "$i/16" \
    | gp -fq > "raw-$i.new"
  diff -u "replay/RAW-THUE-$i.log" "raw-$i.new"
  python3 family-thue.py verify --family support7 --shard "$i/16" < "raw-$i.new"
done | diff -u VERIFY.log -
```
