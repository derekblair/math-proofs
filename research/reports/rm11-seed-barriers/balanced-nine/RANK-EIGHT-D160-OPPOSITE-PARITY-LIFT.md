# Opposite-side Walsh integrality must respect a prescribed parity mask

For [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), this removes the first surviving opposite **mean** candidate in the unpaired five-flip, fourteen-site replay at half-distance 160. It does not exclude all five-flip cases, improve the global cap, or give a Lean result.

## Derivation

In the zero-pair case, at each spatial position without a correction exactly one of the two centered rows is nonzero. At an unpaired correction both centers are nonzero, and the correction belongs to exactly one side. This is the [paired support rule](RANK-EIGHT-D164-THIRTEEN-FIFTEEN-FLIP-EXCLUSION.md). Write a for the known small center and X for the small side's correction support. The integer coefficient of the corrected opposite row is odd precisely when a is zero or the position belongs to X: at an opposite-side correction the centered value and the correction term are both odd, making their combination even. Thus no unknown opposite signs are needed to predict the coefficient parity.

The [paired-Walsh identity](RANK-EIGHT-D164-NINE-FLIP-SIZE-EIGHT-EXCLUSION.md) projects the signed mean onto the known opposite-support half. Its signed antisymmetric difference projects onto the complementary half. Choose the frequency representatives with the leading radical bit zero and drop this coordinate on both frequency representatives and complementary spatial sites. Each is identified bijectively with the six-cube. If u,v are the two phase-normalized palette values, the signed mean is (u+v)/2. Write D(y)=phase(y)(u-v)/8, an integer in [-3,3]. The Walsh transform of the complementary coefficient row c is exactly 4D. The parity mask b of c is known from a and X.

Write c=b+2z. For any cube-coordinate mask M of size d≥2, the Möbius coefficient at M of Hc is (-2)^d times the sum of c over positions containing M. Therefore

    Mobius(D)[M] ≡ (-2)^d / 4 * sum_{x containing M} b(x)   (mod 2^(d-1)).

The parity of each D(y) is determined by its mean. For d≥3, this gives a linear equation over F2 for the one optional extra bit of D(y) modulo four. A sum of these equations with left side zero and right side one is an exact obstruction to any completion. This does not depend on an optimizer or on a floating-point tolerance.

## Replayed candidate

For local corrections k=2, centered weight 70, positive extras 31,116, negative extras 35,47,76,124, the joint checker traces all **eight** admissible mean leaves. They share local correction sites 80,68, opposite radical 99, opposite weight 63, and opposite spectral support size 21. Integrality, occupancy and energy alone admit 128 orientations for each of four means and none for the other four. The prescribed spatial parity is incompatible with **all eight**, already modulo four. The first contradiction, for instance, uses the sum of the equations at masks 13,25,41,45. Each of the eight certificates is checked independently of the full orientation enumeration. In 104 small exhaustive differential controls the full orientation enumerator matched direct evaluation of all palette choices.

```bash
set -euo pipefail
cd exploratory
python3 rank-eight-d160-trace-opposite-integrality.py patch \
  rank-eight-d160-audited-joint-moments.cpp >/tmp/w5-trace.cpp
g++ -O3 -std=c++20 /tmp/w5-trace.cpp -o /tmp/w5-trace
/tmp/w5-trace 5 2 31 35 1 -1 0 47 -1 76 -1 116 1 124 -1 >/tmp/w5-trace.log
python3 rank-eight-d160-trace-opposite-integrality.py input /tmp/w5-trace.log odd >/tmp/w5-odd.in
test "$(grep -c '^OPP ' /tmp/w5-trace.log)" = 8
python3 rank-eight-d160-opposite-parity-cert.py /tmp/w5-odd.in require-all
g++ -O3 -std=c++20 rank-eight-d160-opposite-integrality.cpp -o /tmp/w5-integer
/tmp/w5-integer </tmp/w5-odd.in
python3 w5-opposite-integrality-control.py /tmp/w5-integer
```

The trace disables early success so it emits every accepted mean leaf. Do not interpret the traced driver's terminal means counter, which is intentionally zero after this modification, as proof that no means were accepted.
