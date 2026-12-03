# Exact one-third tests remain undecidable for strongly mixing symmetric transfers

2026-12-03. This is a limitation of generic finite-state approaches to the exact one-third threshold, not of the actual poset class. Positive two-state projective extremum calculations in [REGULAR-CORRIDOR-EXACT-SIGN.md](REGULAR-CORRIDOR-EXACT-SIGN.md) are unaffected.

**Theorem.** For every fixed rational 0<δ<1, there exist at most 13 fixed rational symmetric doubly stochastic 9×9 matrices, one fixed regular language of allowed words over them, and a fixed three-state accepting set, such that the following problem is undecidable: given only a rational initial distribution π, does some allowed word have acceptance strictly below 1/3? This holds with every matrix entry in [(1−δ)/9,(1+δ)/9], even if π is required to lie in that same interval componentwise. All matrices can instead be represented by positive symmetric integer count matrices with a common row and column sum. There is a uniform effective exponential bound on the magnitude of the deviation after any word, so the obstruction is precisely the exact sign, not finite-error approximation.

## Reduction

Start from [Rote, MFCS 2025, Theorem 1(b)](https://doi.org/10.4230/LIPIcs.MFCS.2025.86): six fixed positive doubly stochastic rational 7×7 matrices M_a, a fixed accepting column f and source threshold λ=1/7. It is undecidable whether some source word has α M_w f>λ when the only input is the rational start row α. Set v=λ·1−f, so the sign we wish to preserve is negative.

**Two symmetric rational factors suffice per letter.** This is a form of the [Taussky–Zassenhaus symmetric similarity theorem](https://msp.org/pjm/1959/9-3/pjm-v9-n3-p25-s.pdf). For a self-contained construction, use rational canonical form. On a degree-k companion block C, use the bilinear form G[i,j] equal to the coefficient of x^(k−1) in x^(i+j) modulo the block polynomial. G is symmetric, zero before its antidiagonal, and one on that antidiagonal, hence invertible. Multiplication by x is self-adjoint for this form, so G C is symmetric. The factors G^−1 and G C therefore multiply to C. Take direct sums and transport the factors through the similarity S as S G^−1 Sᵀ and S^−ᵀ G C S^−1. Thus fix M_a=A_a B_a with A_a,B_a symmetric rational.

**Embed into a centered nine-state space.** Take the seven nonconstant columns of the order-eight Sylvester Hadamard matrix and append a zero row, forming U of size 9×7. Then UᵀU=8I and Uᵀ1=0. Set Φ(X)=U X Uᵀ/8. It is rational, multiplicative and zero on the uniform direction on both sides. If J is the 9×9 all-1/9 matrix, encode each factor X as S_X=J+εΦ(X). Choose a fixed rational ε>0 small enough that each of these finite twelve matrices is entrywise within δ/9 of J. All are symmetric and doubly stochastic. In any nonempty coded product, S_X S_Y=J+ε²Φ(XY); more generally the centered component of a product of l factors is ε^lΦ(product of factors).

**Use an ordinary accepting set and a fixed final marker.** Let g be the 0–1 column indicating any three of the nine states, b=g−1/3·1, and y=Uv. They are centered. Set
```
K = (y bᵀ + b yᵀ)/(bᵀb) − (bᵀy) b bᵀ/(bᵀb)² .
```
K is rational and symmetric, K1=0 and Kb=y. A final marker E=J+ηK for sufficiently small fixed rational η>0 is also symmetric, doubly stochastic and within δ/9 of J. Its acceptance column is Eg=1/3·1+ηUv.

The input-dependent start is π=(1/9)·1ᵀ+ρ α Uᵀ/8, with a fixed rational ρ>0 small enough for every probability row α to lie within δ/9 of uniform componentwise. Choose the fixed regular language (⋃_a x_a y_a)* !, where x_a encodes A_a and y_a encodes B_a and ! encodes E. For every source word w, including the empty word,
```
π S_{x_{w1}} S_{y_{w1}} ⋯ S_{x_{wm}} S_{y_{wm}} E g − 1/3
    = ρ η ε^(2m) α M_w v .
```
For the empty word the middle product is the identity; for all other words the product identity and UᵀU=8I give the equality. The sign is unchanged by the positive scaling. Hence any algorithm for the stated nine-state question decides Rote's source instance. No source numerical data except α need be supplied to that algorithm. Clearing a common denominator for all thirteen matrices preserves the stochastic normalization and gives positive symmetric integer matrices of common line sum.

## What uniform mixing does and does not buy

Each S can be written (1−δ)J+δR with R stochastic and sharing the uniform stationary law. For every initial row and every word of length l, the TV distance from uniform is at most δ^l. Checking finite prefixes therefore certifies arbitrary positive tolerances around 1/3; however there is no computable bound in terms of input bit-length on the length of a first strict witness whenever one exists (enumerate all allowed words up to such a bound to decide the source problem). Rationality, a fixed nine-state dimension, fixed alphabet and regular grammar, time reversal symmetry for each step, a shared stationary law, and arbitrarily strong contraction do not fix the exact equality problem.

This is **not** an undecidability result for posets. No realization of the matrices by extension-count transfers of actual posets is asserted. It isolates which kinds of black-box assumptions cannot suffice in a proposed exact higher-port extension of finite-window regeneration. Poset-specific properties of the transfer semigroup, or a new global comparison argument, could still yield an exact theorem.

Run `node check-symmetric-transfer-sign-barrier.js`. The literal exact BigInt replay checks rational factor construction on companion cases, circulant stochastic letters, the centered integer-normalized matrices and the final sign identity on 150 instances, 450 letter factorizations, 85,050 transfer entries and 1,800 words (727 positive, 711 negative and 362 exact ties). This validates the reduction's algebra, rather than empirically testing undecidability. General theorem written, not Lean formalized. Literature checked through hosted index, no actual Google or priority claim.
