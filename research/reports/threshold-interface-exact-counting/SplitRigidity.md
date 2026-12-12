# Split-uniform rigidity of an ordinary threshold gate

There is an infinite family of single integer linear threshold functions on N variables with O(N)-bit weights such that, for every split with at least one third of the **data** variables on each side and over every field, changing the Boolean truth-table matrix to rank ≤r requires
```
Ω( 2^N / (N^7 (r+1)) )
```
entry changes, throughout an exponential range of r. In particular, for r=2^{o(N)} an explicit list of corrections can require 2^{N−o(N)} entries, even with freedom to choose the split and the rank-r approximant after seeing the gate. The family has an independently checkable random construction and a small-exponent deterministic construction. This is a barrier for *ordinary field rank plus literal entry repair*, not for sign rank, approximate counting, implicit repairs, or general #SAT.

## 1. One list with well-spread subset sums on every large sublist

Let n=12000k for a positive integer k and M=11^k. Choose a₁,…,a_n in {0,…,M−1}. For a nonzero character ℓ modulo M, call slot i bad when the representative of ℓa_i lies in the first or last sixteenth of the cyclic interval, excluding endpoints if necessary. Concretely `16(ℓa_i mod M)<M` or `16(ℓa_i mod M)>15M`. For a uniform a_i the product lies uniformly on a subgroup of order Q=M/gcd(ℓ,M). Every such Q is 11 or at least 121. If Q=11 just one value is bad; otherwise the bad fraction is at most (1+Q/8)/Q<1/6.

For independent uniform a_i, let Y_ℓ be the bad count. The potential
`Φ=Σ_{ℓ≠0} 2^{Y_ℓ}`
satisfies EΦ≤(M−1)(7/6)^n < 2^{n/4}. For example (7/6)^4=2401/2592 and 11(2401/2592)^32<1; n/4=3000k leaves abundant slack. Therefore there is one list with Y_ℓ<n/4 for every ℓ. A random list works except with probability at most (M−1)(7/6)^n/2^{n/4}. Deterministically, choose each a_i to minimize the remaining conditional expectation of Φ; its exact value is a sum of terms 2^{Y_prefix}(1+p_ℓ)^{remaining}, with p_ℓ the bad fraction and denominator dividing M. Try all M candidate values and all M−1 frequencies at each step, using integer common denominators. Time is O(n M² poly(n log M)) bit operations; no polynomial-in-n deterministic algorithm is claimed.

For a uniformly random bit subset of a sublist H with h≥n/3, the normalized Fourier coefficient of its sum mod M at ℓ has absolute value
```
Π_{i∈H} |(1+exp(2π i ℓa_i/M))/2|.
```
At least n/12 factors are good and each is ≤cos(π/16)<99/100. The cosine comparison follows from π>3 and the alternating Taylor upper bound at 3/16. Hence the sum of absolute nontrivial coefficients is below M(99/100)^{n/12}<1/2: one can use (99/100)^100<1/2 and 22<2^10, then take the kth power. By Fourier inversion **every residue has at least 2^h/(2M) subset assignments, for every H of size at least n/3**. This is a uniform guarantee on all sublists from the same realized coefficient list, not a separate sampling promise for each split.

## 2. A replicated triangular matrix inside every admissible split

On n data bits x and s=ceil(log₂(n+1)) control bits z use the single gate
```
g(x,z) = [ Σ_i a_i x_i − M·bin(z) ≥ M−1 ].
```
Set N=n+s. In any split let h,j≥n/3 be the data counts on the row and column sides (so h+j=n); the control bits can be on either side. For each residue r choose a row-side actual quotient u with at least 2^h/(2Mn) rows having sum uM+r, and a column-side actual quotient v with at least 2^j/(2Mn) columns having sum vM+(M−1−r). This follows by grouping each heavy residue by its at most n possible integer quotients. There are at most n² possible (u,v), so at least d≥M/n² ordered residues use the same pair. Fix the controls at u+v, which fits in s bits. For the chosen rows and columns, indexed by these ordered residues and their duplicates, the gate is exactly [r_row≥r_column]. Their multiplicities per level are at least L_X=2^h/(2Mn) and L_Y=2^j/(2Mn). The quotient selection may differ by split but the gate itself does not.

## 3. Rigidity with duplicate rows and columns

Use K=2(r+1) and assume 4(r+1)≤d. Divide the d levels into K consecutive intervals, of length at least floor(d/K). From each interval choose one uniformly random row from its top half of levels (the largest floor(length/2) levels) and one independently random column from its bottom half, counting duplicates. These pools contain at least d L_X/(6K) rows and d L_Y/(6K) columns per interval. Every sampled K×K matrix is unit lower triangular, over any field, including on its diagonal. If the full comparison matrix was changed on E entries to get rank ≤r, every such sample contains at least K−r changes: each changed entry is a rank-one perturbation and restriction cannot increase approximant rank.

An individual changed entry is sampled with probability at most 36 K²/(d² L_X L_Y). This uses the disjoint pools; it is not necessary for different sampled cells to be independent. Averaging the compulsory K−r changes gives
```
E ≥ d² L_X L_Y / [144(r+1)]
  ≥ 2^n / [576 n^6(r+1)].
```
The same lower bound applies when the approximant is first restricted by the control fixing. Since 2^s<2(n+1) for these n, this is the stated Ω(2^N/(N^7(r+1))). It holds whenever 4(r+1)≤M/n² and thus on an exponential rank range as n grows. Any split balanced in N bits in the usual half-and-half sense has the required data counts for all sufficiently large n.

The inverse-r scale is essentially expected for Ferrers matrices. In any split sort columns by their affine score and partition them into r contiguous blocks. Round each row's boundary to a block endpoint to make at most one block's width in errors per row; columns in a block are identical and rank is at most r. The ordinary unreplicated triangular rigidity is classical. The added ingredients here are one threshold gate that works against **every** balanced split, the multiplicity needed to get a lower bound relative to the full input cube rather than a thin subcube, and exact support for arbitrary field approximants.

## Scope and independent checks

Over the reals the associated sign matrix has sign rank at most two, by the additive row/column score expression with a half-unit shift for ties. And a single threshold gate has an exact meet-in-the-middle count with sorted half sums. Thus this theorem cannot itself give a threshold circuit lower bound, a lower bound on decision or counting, or a P versus NP result. It rules out a universal recipe that needs both subexponential *ordinary* rank and an exponentially smaller-than-exhaustive explicit exception list. The error predicate may instead admit an implicit description.

Seven Lean lemmas check the local integer estimates, digit cancellation, and interval arithmetic with the standard Lean kernel axioms only, not the Fourier or rank proof end to end. Independent Node replay checks 120 exact conditional expectation steps (moduli 11, 121, 1331), 13,442 small admissible splits, 159,246 literal quotient tableaux, 12,245,240 representative cells, and rank-one brute force over F₂ for a replicated fixture. These finite fixtures check the pieces, not asymptotic construction bounds.

Primary context: [Pudlák–Vavřín, exact triangular rigidity](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/CMUC/pdf/cmuc9102/pudlak.pdf); [Alman–Williams, probabilistic rank and rigidity](https://arxiv.org/abs/1611.05558); [Williams, exact counting for ACC∘THR](https://theoryofcomputing.org/articles/v014a017/); [Jalan–Moshkovitz on Abelian Cayley expanders](https://arxiv.org/abs/2105.01149) is related to explicit character samplers, not used in the construction. Public index screened for related statements. No novelty or priority claim.
