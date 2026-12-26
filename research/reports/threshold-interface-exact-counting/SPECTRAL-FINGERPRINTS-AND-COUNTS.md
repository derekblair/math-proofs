# Exact spectral fingerprints and certified threshold counts

For an explicitly encoded rational signed score S=c+Σ_j w_j T_j on n uniform Boolean variables, where each T_j is a linear threshold test, we can **deterministically recover all Fourier modes carrying at least a specified fraction of the variance** in time 2^{ceil(n/2)}·poly(I,1/τ). I is the full circuit description including the n sites and τ is that fraction. If there are at most t nonconstant modes, a variant finds and certifies the entire spectrum in time 2^{ceil(n/2)}·poly(I,t), without any minimum nonzero coefficient assumption.

Given a recovered t-mode spectrum of rank r, an exact weighted syndrome count gives the threshold's acceptance in time poly(I,t)·min(2^r,2^{ceil(t/2)}). For an approximation, exact variance or fourth-moment residuals give a rigorous threshold interval, which can be useful even if a Gaussian certificate is not. None of this promises a small representation or margin in arbitrary poly-width THR∘THR.

## 1. Exact correlations at half exponent

Let f=S−E S and use normalized Walsh coefficients in the basis χ_a(x)=(-1)^{a·x}. The autocorrelation
```text
C(v)=E_x f(x)f(x+v)=Σ_a hat(f)(a)^2 (-1)^{a·v}.
```
Addition is XOR. Both f and any fixed shift are signed LTF sums, so we can evaluate C(v) in half-exponential time by expanding products of two indicators. A conjunction of a fixed number of LTFs is a fixed-dimensional orthogonal dominance join of the score vectors of the two independent halves. Exact handling of ties uses weak dominance in the accepted direction. For a desired signed parity sum, multiply each left/right assignment by its own ±1 parity weight and use signed sums in the range tree. In particular an individual Fourier coefficient of f is computable exactly in the same time. Rational inputs can be scaled once by a product of denominators of combined bit length O(I), so all exact bit complexity is polynomial in the submitted input plus n.

## 2. Deterministic finite-field bucket recovery

Partition a∈F₂ⁿ into blocks of k bits, treating them as coefficients of a polynomial of degree <l=ceil(n/k) over a field of size Q=2^k. For each field element s hash a by evaluation, H_s(a). This map is linear over F₂. Two distinct a values collide for at most l−1 choices of s. A field representation can be found deterministically by searching binary irreducible degree-k polynomials in poly(Q) time.

A bucket of H has exact energy E_b=Σ_{Ha=b}hat(f)(a)^2. Apply the Walsh transform on k bits to the array C(Hᵀu), and divide by Q, to obtain all E_b. Similarly transform C(Hᵀu+e_i) to obtain the signed bit energy E_b(0)−E_b(1) for each coordinate i. For every nonempty bucket decode by its energy-majority bits and verify the candidate by a separate exact coefficient query; this verification discards spurious or zero decodes. Exact ties may be decoded arbitrarily.

Let V=Σ_a hat(f)(a)^2, which is the exact variance; if V=0 the score is constant. For each heavy a with hat(f)(a)^2≥τV, the mean total collision energy from all other modes is at most V(l−1)/Q. Take Q≥4n/τ. Some seed has collision energy ≤τV/4, so the heavy coefficient controls every bit of its bucket and is decoded. No randomness or maximum pointwise-amplitude normalization is needed. The number of shifts and proposed candidates is polynomial in n and 1/τ.

If the exact support has ≤t elements, take Q>n(t−1), with a harmless constant-size floor. Each support element has a seed where it collides with no other support element, by the union bound on the number of bad seeds. Exact decoding therefore captures even arbitrarily small coefficients. Compare the recovered squared sum with the independently computed V. Equality proves that no other coefficient exists, by Parseval. If the test fails, a promised t-sparse representation cannot have been present. This algorithm can also certify exactness in occasional larger-support cases.

Sparse Walsh transforms and deterministic sparse recovery are prior work (see [Cheraghchi–Indyk](https://arxiv.org/abs/1504.07648)); under a pure sparsity promise, a faster separation of recovery from verification can follow from that literature. The interface here uses the exactly evaluable autocorrelation of a succinct LTF score, relative squared energy and an unconditional exact completeness certificate. No priority claim.

## 3. Exact or approximate acceptance

For a selected set A of t verified Walsh modes, let g=E S+Σ_{a∈A}hat(f)(a)χ_a. The vector of their phase bits is uniform on the image of a t×n binary linear map of rank r. Enumerate its 2^r distinct images if r is small. Alternatively obtain a basis of t−r parity checks on the t phase bits from elimination among the t input rows. Split phase bits in half. Group one half by its parity-check syndrome and sort rational partial scores inside groups; for the other half count scores above the required cutoff in the matching syndrome so that the whole syndrome is zero. This counts every valid phase vector once, with equal weight 2^{-r}; ties use the original ≥ convention. Time is poly(I,t)·2^{ceil(t/2)}, independent of how the code dependencies are arranged. If the total residual variance is zero the result is exact for S.

In general R₂=E(S−g)^2=V−Σ_{a∈A}hat(f)(a)^2 is exact. For rational δ>0,
```text
P(g≥T+δ)−R₂/δ² ≤ P(S≥T) ≤ P(g≥T−δ)+R₂/δ².
```
Clip endpoints to [0,1]. One may substitute R₄/δ⁴ from the exact fourth residual moment whenever smaller. When expanded, parity factors from g multiply into one character, so each term is at most four LTF tests and one signed parity weight, using the same meet-in-middle routine. This variant is rigorous at atoms and with arbitrary signed top weights; it may give a wide interval when the residual is large relative to the threshold margin. For example, low-dimensional or sparse high-degree phase scores need not be close to a Gaussian at all, yet complete recovery makes this method exact.

Replay `replay-spectral-fingerprints.cjs` uses a literal Walsh transform as an independent reference for 28 spectra, checks 16,782 nonempty bucket decisions and 174,685 product-indicator contributions, checks all heavy modes in six dense instances, and verifies 110 exact syndrome-constrained threshold counts including ties. General algorithms and time bounds are written rather than end-to-end Lean-certified.
