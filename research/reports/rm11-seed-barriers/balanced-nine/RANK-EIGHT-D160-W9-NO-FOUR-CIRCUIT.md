# Half-distance 160 and nine flips: the original correction set must contain an affine plane

**Exact mathematical/computational subcase closure, not a Lean closure.** In the nine-flip endpoint branch of Lou–Xu–Wang, arXiv:2610.17897v2 Open Problem 1, the nine original correction positions cannot have distinct pair differences. Thus at least four distinct original positions have xor zero and the nine positions are affinely dependent. Neither the entire nine-flip branch nor the global 160 endpoint is ruled out.

## Scope and input

The earlier [double-pair report](RANK-EIGHT-D160-NINE-FLIP-DOUBLE-PAIR-CUTS.md) reduced the no-original-four-circuit case to a rank-eight original correction support and one normalized count-four centered-weight-78 chart with extras `57 86 115 124` and signs `++--`. Any depth-12 unpaired direction must then come from this chart. The earlier [oriented-cut report](RANK-EIGHT-D160-W9-ORIENTED-THREE-CUTS.md) enumerated all 83,328 quotient bases and allowed offsets in each of 27 projected plane representatives. It reduced the 9,508,003 relaxed projected completions to 97 by the mandatory orientation of the three-cuts; 88 remain after imposing the forced quadratic equations for the normalized opposite support. The checked input is `w9-sidon-b-quadratic-survivors-0902.jsonl`. All are necessary candidates only.

## Parseval contradiction

After the earlier translation of the 19-point opposite spectral support B, its xor is zero. For nonzero projected cut d let b(d) count its elements on the negative side. Each b(d) is even, and q(d) = b(d)/2 modulo 2 is quadratic, since for even b it has the parity of binomial(b,2). Once a quadratic coefficient assignment is chosen, each b(d) must lie in the residue class 2q(d) mod 4. For every d and each such b in [0,19] the two ambient negative counts are a(d)+b and a(d)+19-b. Require each between 12 and 19 inclusive, and if either equals 12 or 19, require that particular size-twelve lift to be a two- or four-subset sum of the nine original correction positions. The two complementary folded labels have the same subset-sum support.

Writing W(d)=19−2b(d), the finite Walsh orthogonality identity gives

`sum_d W(d)^2 = 128 * |B| = 2432`.

Indeed each ordered pair contributes the complete sum of the character of its xor, which is 128 for equal points and zero otherwise. The checker computes 361 for d=0 and the maximum allowable W(d)^2 at each of the other 127 directions. Summing these independent maxima gives a valid upper bound even without any other consistency between directions.

All **4,175** possible quadratic assignments over the 88 projected completions have total energy cap at most **2,112**, strictly below **2,432**. None is rejected using a heuristic or tolerance. Without the quadratic residue, the corresponding caps range from 2,464 to 2,688, so the new condition is essential to this check. Even one possible solution for this Boolean-function branch would produce one of these 4,175 assignments and contradict orthogonality.

Two exact replays agree. The first enumerates quadratic assignments using a high-bit echelon system and includes synthetic controls for the Walsh identities. The second independently constructs the actual lifted pair and four-subset support, carries out low-pivot elimination and enumerates all free coefficient tuples, then derives 2,112 again. The replays are arithmetic checks external to Lean. This closure does not affect the five unconditional chart obligations, since those can include original four-circuits. The overall half-distance cap remains 160.

Reproduce with Python 3:

```sh
python3 w9-sidon-opposite-fourier-0912.py w9-sidon-b-quadratic-survivors-0902.jsonl /tmp/w9-survivors.jsonl
python3 w9-sidon-parseval-independent-0912.py w9-sidon-b-quadratic-survivors-0902.jsonl
```

## Lean component

`WalshParseval.lean` now verifies the integer Boolean-cube transform, the exact signed coefficient from the negative cut count, the Parseval equality for indicators, and the contradiction from a pointwise cap with sum at most 2,112 on a 19-point support. The corresponding run is in `WALSH-PARSEVAL-LEAN.log`. The enumeration producing the cap, and the previous chart reductions, remain outside Lean. This is not a Lean verification of the whole subcase.
