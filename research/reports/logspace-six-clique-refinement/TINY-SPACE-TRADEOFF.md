# Exact Max Cut with a small exponential workspace budget

Written proof, not Lean-verified or independently reviewed; no priority claim. Exact unweighted Max Cut (or Max-2-SAT on polynomial-size formulae) has a deterministic algorithm in O(1.9805^N) time using O(2^(0.033N)) workspace. This is a separate time–space point, **not** a polynomial-space claim. The [1.9876^N polynomial-space bound](SELECTED-FACTORED-SUPPORT.md) remains available if exponential workspace is disallowed. Up to polynomial input factors the same algorithm works for explicitly listed Boolean pairwise objectives with polynomial total integer magnitude.

The new step is to batch the two inner half sums of the factored branch by square matrix multiplication. The direct branch, implicit assignment graph, and exact witness reconstruction are unchanged.

## Matrix blocks at fixed contracted indices

Use q=2^11 and t digits in each of the four wide roles, as before. Fix a swap set S and a contracted pair of strings. Its left factor L(e) depends only on e and is computed as before. The right factor at e is a sum over f of the edge ef times P_1(e,f)P_2(e,f). For a particular half, its unevaluated pair variants (a',c') form a list of length r=2^(t−s_i) including possibly zero terms; generating any variant from its binary counter is polynomial in t. The expression of that half has the separable form
```
P_1(e,f) = Σ_j A(c'_j,e) [sign(j) A(a'_j,f) A(c'_j,f)],
```
where A denotes the appropriate role-specific adjacency predicate. The other half analogously uses b',d'. Thus each P_i is a product of an E×r matrix and an r×F matrix. The signs cause no precision problem.

Take square blocks of side B=2^(4t/5), with t a multiple of five. For each (e-block,f-block), compute both P_i by scanning grouped inner blocks of B variants and keeping just two B×B output accumulators for the current block. A streamed L(e) block can be kept across its f-block scans. Multiply each pair of accumulated entries by adjacency ef and L(e), add to the scalar answer, and release the block. All matrix entries can be produced on demand. When E,F,r≥B, the time for one P_i across all (e,f) is soft-O(E F r B^(−3/5)), since there are O(E F r/B³) square products and ω<12/5, e.g. [Williams–Xu–Xu–Zhou](https://arxiv.org/abs/2307.07970). The entry preparation and final entrywise products also fit: preparation is at most quadratic per block; final EF work is no larger than EF r B^(−3/5) when r≥B.

For explicit storage control, use a fixed rational bilinear matrix product recursion with exponent at most 12/5, available with fixed slack from ω<12/5. Evaluate each product subcall sequentially; input, output and a constant number of subordinate buffers have total O(B²) ring elements by geometric summation over the recursion. One fixed prime avoiding the finitely many base-circuit denominators allows the same identities modulo its powers. Use O_k(log n) bits per residue (equivalently O(N) bits in the implicit assignment instance) and centered recovery at the end; the deterministic inputs are 0/1 and all abstract counts have polynomial magnitude in the role domain sizes. This adds only polynomial factors, and avoids floating point or exponentially large-exponent weights.

## The selected branch satisfies the block hypotheses

Write s=s_1+s_2, A=2^(s−t)(2^(−s_1)+2^(−s_2)) and D=q^(−s), the old normalized second-term costs. Select the factored method only if
```
2^(−12t/25) A ≤ D.
```
Since A≥2^(s/2−t), this implies s≤74t/575. Hence each r_i≥2^(501t/575)>B, so the batching estimate is valid on precisely the branch that uses it. The e,f dimensions chosen below are also at least B. This is not an assumption on unselected masks.

The factor B^(−3/5)=2^(−12t/25) multiplies the old factored second-term bound. Using alpha=9/16 and the [certified half-digit geometric mean](PAIRWISE-BOOLEAN-CSP.md),
```
Σ_S min(2^(−12t/25) A,D) ≤ 2·2^(−(7/16+(9/16)(12/25))t)
                        = 2·2^(−0.7075 t).
```
The selected subset count, using binomial weights 16^(−s) and 17^11<2·16^11, is bounded by 2^((2/11+296/575)t), which is less than 2^(0.7t). The preliminary factored term is therefore at most soft-O(E M⁴ 2^(0.7t)), not the count over all subsets. The preliminary direct term still sums to soft-O(F M⁴ 9^t).

## Time and space after the Boolean reduction

Let t=10u with u=floor(N/493), allocate widths 110u,110u,110u,110u,39u,14u, and assign the bounded leftover to the e block. Thus M=2^(11t), E≥2^(3.9t), F=2^(1.4t). Relative to E F M⁴, both preliminary terms save at least 0.7t bits (use 9^40<2^127), and the combined second terms save 0.7075t. The total is poly(input size) 2^(486u), with workspace poly(input size) B²=poly(input size) 2^(16u). Exact comparisons
```js
if ((2n*575n+296n*11n)*10n >= 7n*11n*575n) throw Error("selector exponent");
if (501n*5n <= 4n*575n) throw Error("inner block dimension");
if (19805n**493n <= 10000n**493n*2n**486n) throw Error("time base");
if (16n*1000n >= 33n*493n) throw Error("workspace exponent");
```
give the stated time and space with strict polynomial slack (for polynomial-size inputs). Very small bounded N can use brute force. The space permits storing B² elements, so this algorithm should not be compared to the polynomial-space bound as though both had the same resource use.
