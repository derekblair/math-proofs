# Paired radical moments exclude nine high-rank low-cut scopes

In the 31-point, affine-rank-eight, weight-136, half-distance-158
reduction of [Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the [preceding exclusions](RANK-EIGHT-D158-THIRTY-ONE-POINT-LOW-CUT-RANK-AT-LEAST-SIX.md)
leave short ranks six and seven at minimum cuts eight and nine.
This screen excludes nine of the 60 remaining chart/correction
scopes, including two entire chart classes. It does not resolve
the other scopes or the original open problem.

## Pair constraints

Fix the radical direction $z\ne0$ and phase-support bit $h$.
Put $e=(-1)^h$. Split the local corrections into the active
half $x\cdot z=h$ and the inactive half $x\cdot z=1-h$.
If their transforms at a representative $y$ of the frequency pair
$\{y,y+z\}$ are $c,d$, the total transforms on the pair are
$c+d$ and $e(c-d)$. The two phase signs are $s$ and $es$.
Write $a,b$ for the two centered entries. Test both character
congruences and both palette conditions together.

Let $p$ be the number of active corrections out of the total $k$,
and let $q_a$ be the active portion of the $q$ zero-centered
corrections. Over one row from each pair, the necessary identities are:

| Quantity summed | Exact total |
| --- | --- |
| $c^2$ | $64p$ |
| $d^2$ | $64(k-p)$ |
| $sc$ | $8p$ |
| $(a+eb)c$ | $128(p-q_a)$ |
| $(a-eb)d$ | $128(k-p-q+q_a)$ |

The two energy identities follow from Walsh Parseval applied to
each half. The signed-pin mass is $16p$. Its pair contribution is
$2sc$, proving the third identity. Parseval for the cross sums
counts only ordinary corrections, each aligned with the centered
sign. The implementation also checks linear combinations such as
$c^2-8sc$ and $(a+eb)c-16sc$. Bounds and the gcd of local
differences give safe tests of the exact totals, not sufficient
conditions for any remaining candidate.

When $p=0$ the [empty-pair obstruction](RANK-EIGHT-D158-THIRTY-ONE-POINT-LOW-CUT-RANK-AT-LEAST-SIX.md)
first removes any radical joining two zero centered entries.
The remaining paired menus admit an exact two-coordinate sum
test for energy and cross, rather than just interval tests.

## Exact scope exclusions

| Minimum cut | Short rank | Chart | Corrections | Centered weight |
| --- | --- | --- | --- | --- |
| 8 | 6 | 1 | 10 | 88 |
| 8 | 6 | 2 | 10 | 94 |
| 8 | 6 | 4 | 12 | 58 |
| 8 | 7 | 0 | 3 | 85 |
| 9 | 6 | 1 | 10 | 84 |
| 9 | 6 | 6 | 10 | 96 |
| 9 | 6 | 7 | 12 | 78 |
| 9 | 6 | 9 | 10 | 84 |
| 9 | 6 | 10 | 8 | 66 |

Chart 4 at cut eight and chart 7 at cut nine each had only this
one correction count. Across the 60 scopes, 2,557 zero-mass
$(q,z,h)$ slots and 98,207 positive-mass $(p,q,q_a,z,h)$
slots remain after the screens. No slot is claimed realized.
The menu generator agrees in 5,000 tests with a separate
enumeration of unrestricted transform pairs followed by the split.

Decode [the replay source archive](min89-pair-replay.tar.gz.b64)
with base64 and verify its compressed SHA-256
**e5b6050419ed65490ed9397430b2b2f658bd68633bfad26c2452dff88bcd55d4**.
Extract into a fresh directory and run replay.sh to regenerate the
60 recentered moment checks, both paired screens and their audit.
Lean 4.34.1 verifies the pointwise pair identities for energy, signed
mass and centered cross sum in RadicalPairMomentIdentities.lean.
The finite search and the reduction from the original Boolean
function are not end-to-end Lean.
