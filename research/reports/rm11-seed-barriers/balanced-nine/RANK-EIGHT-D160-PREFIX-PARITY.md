# A prefix-level opposite-parity screen

This extends the [zero-pair opposite parity obstruction](RANK-EIGHT-D160-OPPOSITE-PARITY-LIFT.md) from complete mean assignments to partial assignments in the exact search for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is a necessary screen for the zero-pair case, not a closure, a Lean verification, or an asymptotic speed claim.

Fix the loss count L, the mean root z(y), and its sign-normalizing quadratic phase. If n(y) of the L selected changes are negative on cut y, the mean is z(y)-2L+4n(y). For palette values u,v the orientation D(y)=phase(y)(u-v)/8 has parity (6-mean)/4. The mod-two value of n(y) is L times the phase sign bit plus an affine function: each choice adds the same phase sign bit, a Walsh character's linear bit, and a constant from its sign. Therefore D's parity differs from a fixed reference eta by an affine function, independent of how much of the subset is assigned. Modulo two, the Möbius coefficients of degree at least two are fixed. If they do not match the prescribed opposite spatial parity, the entire loss case is impossible.

For modulo four write D(y)=parity(y)+2e(y). With eta now known to have binary degree at most two, and an affine bit l, the integer lift of eta XOR l is eta+l-2 eta l. The integer lift of an affine bit has all Möbius coefficients of degree at least three divisible by four, by expanding the parity of its linear bits. The product eta l has binary degree at most three, so its higher-degree integer Möbius coefficients are even. Thus the degree-at-least-four Möbius coefficients of parity(y) modulo four are unchanged by the unknown affine term. They give coefficient equations with fixed right sides for e(y).

At a partial assignment only allow e(y) to be nonzero at a frequency whose remaining cut mask permits a nonextreme mean. The extreme means are 6 and -18, where u=v and D=0. Keeping all other orientations free is a relaxation. An inconsistent binary linear system rejects the entire subtree; the final leaf check also uses the degree-three equations with the actual mean. Nonzero pair counts do not use this screen.

512 randomized sign/character/loss identities and 256 direct Fourier-positive controls passed. The integrated replay rejects the previously certified eight-leaf case with the same three local budget checks. Further case runs are in progress.

```bash
set -euo pipefail
cd exploratory
python3 rank-eight-d160-prefix-parity-control.py
python3 rank-eight-d160-prefix-parity-patch.py \
  rank-eight-d160-audited-joint-moments.cpp >/tmp/rm9-prefix-parity.cpp
g++ -O3 -std=c++20 /tmp/rm9-prefix-parity.cpp -o /tmp/rm9-prefix-parity
/tmp/rm9-prefix-parity 5 2 31 35 1 -1 0 47 -1 76 -1 116 1 124 -1
```
