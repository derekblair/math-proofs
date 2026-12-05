# A rank-eight 31-point binary affine set always has a cut of size at most eleven

This narrows the 31-point weight-136, distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). It concerns the unsigned point set and does not assume a signing. It does not exclude the 31-point branch at smaller cut sizes or solve the original balanced-nonlinearity problem. Verification is written reasoning plus two independent exact integer implementations, not Lean.

## Reduction

The [unique short-side reduction](RANK-EIGHT-D158-THIRTY-ONE-POINT-TWELVE-CUT-UNIQUE-SHORT-SIDE.md) gives a maximum possible minimum cut of twelve. If twelve were attained, the split would have a unique short side up to affine equivalence. In tangent coordinates identify it with

    S = [0,1,2,4,8,16,32,64,124,115,86,57].

Let U and V be the unsigned Walsh transforms of S and the opposite 19-point set T. The ambient lifts imply that |U(y)|+|V(y)| ≤ 7 for each nonzero tangent direction y. Translating T independently is an ambient shear/translation fixing the original S side, and preserves these bounds. Because |T| is odd, it uniquely normalizes the XOR of T to zero.

For each y, let c(y) be the number of points t in T with binary dot product y·t=1. Then V(y)=19−2c(y); the normalized XOR ensures c(y) is even. The function Q(y)=c(y)/2 modulo two is a polynomial of degree at most two, with Q(0)=0. Indeed for binary bits b₁,…,b₇ their XOR, as an integer modulo four, is Σ bᵢ−2Σᵢ<ⱼ bᵢbⱼ. Sum this identity over t with bᵢ=yᵢtᵢ. The coefficient of each linear term is even by the XOR normalization, and each quadratic coefficient is even already. Divide the congruence by two to obtain Q.

The possible Walsh values are:
- Q(y)=1: −1, and also 7 only when U(y)=0.
- Q(y)=0: 3, and also −5 only when |U(y)|≤2; neither is allowed when |U(y)|=6.

On all sixteen directions where |U|=6 one therefore has Q=1. These are sixteen independent affine-linear conditions on the 28 polynomial coefficients. Exactly 4,096 coefficient assignments remain.

For a fixed assignment, take the base value −1 or 3 according to Q and let F(0)=19. A change −1→7 costs 48 in squared Walsh energy; a change 3→−5 costs 16. Parseval for a Boolean indicator of 19 points requires total energy 128·19=2,432. Exactly nine quadratics permit the required energy. For every such quadratic the only possible choice is to raise all sixteen eligible values to 7 and lower 38 of the 40 eligible values to −5. This leaves precisely 9·binom(40,2)=7,020 spectra.

Every one of these spectra fails the inverse-Walsh indicator test: after an unnormalized inverse transform, each entry must be either 0 or 128. The first failure is at input 1 for 5,880 spectra, at input 2 for 1,056 spectra, and at input 3 for the remaining 84. Thus no 19-point opposite support exists, even before considering its signs. No 31-point case remains with minimum cut twelve.

## Exact replay

Run from this directory. Python uses GF(2) elimination on all 28 polynomial coefficients and a direct inverse-Walsh check. The independent C++ replay enumerates all 2²¹ homogeneous quadratic parts in Gray order, recovers the linear part from a separately constructed one-to-one lookup, and uses the butterfly inverse transform. Neither uses a numerical solver.

    python3 reconstruct31.py
    g++ -std=c++20 -O2 -Wall -Wextra -pedantic independent31.cpp -o /tmp/independent31
    /tmp/independent31

Expected outputs are in [terminal-quad31.log](terminal-quad31.log).

## Sharpness of the unsigned bound

The maximum possible minimum cut for 31 points of affine rank eight is exactly eleven. The explicit 31-point support in [witness31-min11.py](witness31-min11.py) attains eleven: each of the 255 nonconstant linear directions cuts off at least eleven and at most twenty points, and some attain eleven. The test also rules out any containing affine hyperplane, so the support has full rank. This support is an unsigned extremizer; no signing or balanced Boolean function is claimed.

## Lean verification of the finite reconstruction

Two standalone Lean 4.35.0 files independently certify the finite checks from the fixed short-side representative. The [matrix check](FiniteRankEightMin12Matrix.lean) verifies the Walsh masks, the ranks 16 and 12, the particular solution and the homogeneous directions. Together these numerical facts give the 4,096 normalized quadratic rows. The [enumeration check](FiniteRankEightMin12Enumeration.lean) uses 64 blocks of 64 rows to verify that only the nine listed candidate energy profiles are possible. Each needs 86 units of additional energy, has at most sixteen rises of three units and forty decreases of one unit, and therefore uses exactly sixteen rises and thirty-eight decreases. For every way to omit two of the forty decreases, the kernel verifies that one of inverse coordinates 1, 2 or 3 fails to be 0 or 128. This covers all 7,020 candidate spectra. The bit count is computed in 32 four-bit chunks, with the 16 digit weights separately kernel-checked.

Run each file separately with `lean --trust=0 -DwarningAsError=true`. The [recorded output](FiniteRankEightMin12-lean.log) uses ordinary `decide`, not a native oracle. Parseval, the correspondence between a rank-eight cut and the unique unsigned representative, and the derivation of the quadratic constraints above remain written mathematics rather than end-to-end Lean theorems. The full balanced-nonlinearity conjecture remains open.
