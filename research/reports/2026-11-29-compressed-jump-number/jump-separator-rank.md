# Separator-rank lower bounds for exact jump counts

This is a lower bound on an **explicit bilinear separator-summary model**. It is not a runtime lower bound for arbitrary algorithms, nor does it preclude changing the decomposition or using nonlinear or graph-specific state representations.

For fixed t≥1 distinguish an antichain interface X={x₁,…,xₜ}. In a gluing matrix the row is a left attachment, the column a right attachment, and the entry is the requested count in their union over X. A summary with d coordinates on each side and a fixed bilinear recombination has rank at most d. A sum of such factorizations is limited by the sum of their inner dimensions. We work over the rationals; the same construction survives over a prime field of characteristic larger than the block parameter.

For k≥t+1, let r=floor((k−t−1)/(2t)). There are attachment families for which the rank of the matrix of marked k-block counts is at least (r+1)^t. For exact jump count 2k, the matrix has the same lower bound. The unpadded examples glue to disjoint chains, so this is a bound for the **specified** t-label interface, even when the cover graph could admit much smaller separators.

## Marked block count

D_k(P) counts linear extensions split into k nonempty consecutive increasing blocks. An order is counted once for each valid choice of boundaries; consecutive comparable elements may lie on different sides of a chosen boundary.

For each i place a chain of aᵢ elements below xᵢ on the left, and a chain of bᵢ elements above it on the right. The left also contributes a disjoint chain of length z≥1. The glued poset is the disjoint union of this slack chain and the t chains of sizes aᵢ+bᵢ+1. In this poset, each increasing block is monochromatic under chain labels. Split each chain into its assigned number of positive pieces and interleave those pieces (allowing adjacent blocks of the same color). Thus, for m₀+⋯+mₜ=k, all mᵢ≥1,
```
D_k = Σ [k!/(m₀!⋯mₜ!)] binom(z−1,m₀−1) · ∏ᵢ binom(aᵢ+bᵢ,mᵢ−1).
```

For each a₁,…,aₜ, vary z from 1 to k−t. Evaluation on these integers is unit triangular in the binomial basis binom(z−1,j). Extract its coefficients by row operations, then multiply the coefficient at index m₀−1 by m₀! and sum across indices. This is a row-only operation independent of b.

Now restrict aᵢ,bᵢ∈{0,…,r}. Since Σᵢ(aᵢ+bᵢ+1)≤2rt+t≤k−1, after removing the slack's factorial the sums in m₁,…,mₜ are independent: each choice of all nonzero binomial terms leaves at least one slack block. The derived square matrix on the a,b vectors is k! times the t-fold Kronecker product of the matrix
```
K(a,b) = Σ_{j≥0} binom(a+b,j)/(j+1)! ,
a,b∈{0,…,r}.
```
By Vandermonde convolution K=B H Bᵗ with B_{a,s}=binom(a,s) and H_{s,u}=1/(s+u+1)!. The binomial matrix B is unit triangular. Scale row s of H by (s+r+1)!; column u is now the evaluation on s=0,…,r of the monic degree-(r−u) polynomial ∏_{j=u+2}^{r+1}(s+j). These columns are independent by the triangular monomial change of basis and the Vandermonde determinant. Thus the derived square is invertible. Row operations cannot increase rank, proving the claimed lower bound.

## Exact even jump count

A jump is a pair of consecutive incomparable elements. Add a second disjoint slack chain of length z₀≥1 to the left. An extension with exactly 2k jumps consists of 2k+1 maximal monochromatic runs. The new slack chain has at most k+1 runs, and reaching k+1 forces it into all the odd positions. As a polynomial in the binomial basis in z₀−1, extract coefficient index k: for a fixed maximal-run type word with m runs of the new slack, the occurrence count factor is exactly binom(z₀−1,m−1), so the top coefficient selects precisely those words with k+1 slack runs. The remaining even positions are k ordered nonempty monochromatic blocks from the old chains, with no constraint on whether adjacent even positions use the same old color (they have a slack run between them). Hence the extracted coefficient is exactly D_k of the old poset. The extraction uses only row operations, evaluating z₀=1,…,k+1. Apply the D_k rank proof.

The antichain interface still works if both side sizes, or their sum, are supplied as fixed global advice, with a polynomial loss in rank. Choose the largest column class of a fixed value of Σbᵢ, at least (r+1)^t/(tr+1) columns. These columns stay independent in the derived invertible square. Pad each left attachment to a common size with a series prefix below everything, placing it below all its own vertices and interface vertices (hence below the right chains by transitivity). This induces no additional relation among the original vertices and adds only bumps, so every exact jump coefficient, and hence every relevant matrix entry, is unchanged. The right sizes were already fixed. This variant applies to exact jump scores, not directly to D_k, whose arbitrary block cuts can change under series padding.

## Verification and scope

Gemini 4 Neon XHigh proposed the slack-coefficient reduction and factorial matrix. The derivation, dimensions and fixed-size scope were reviewed independently. The Lean companion checks the factorial row-scaling identity and a small determinant, not the full rank theorem. The executable check compares 587 exact coefficient identities against a separate word DP and checks six predicted ranks modulo 1009, which suffices to confirm those finite nonzero minors over the rationals.

[Rank-based connectivity compression](https://arxiv.org/abs/1211.1505) and [rank plus reductions for a counting lower bound](https://arxiv.org/abs/1709.02311) are related methods. [Kozma and Tan's current preprint](https://arxiv.org/abs/2611.23653) counts total extensions and computes minimum jumps on expanded input in polynomial space; it does not claim the exact-score separator result studied here. The present statement uses a fixed local interface and exact numerical summaries, not a complexity-class separation. Direct Google exact-query access was unavailable; no priority claim.
