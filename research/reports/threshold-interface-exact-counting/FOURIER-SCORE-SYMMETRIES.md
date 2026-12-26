# Exact discovery of hidden XOR symmetries of threshold scores

Input: S(x)=sum_j c_j 1[w_j·x≥b_j] on x in F₂^n; c_j,w_j,b_j are arbitrary exact reals, and negative output weights are allowed. Real arithmetic, order and exact zero are unit cost, as in the companion notes. The direction of a weak or strict gate can be handled with the appropriate bound in a sorted query. Polynomial-bit rational inputs also fit bit-cost random access with polynomial overhead: clear denominators per gate and for the outer coefficients, and all integer accumulators add only O(n+log m) bits beyond the input-dependent lengths.

**Theorem.** Deterministically find the entire XOR-period space K={v:S(x⊕v)=S(x) for all x} in poly(m,n)·2^(2n/3+O(1)) operations. Equivalently find the span W of all nonzero Walsh frequencies, including arbitrarily small coefficients and exact cancellations. No promise of low Fourier dimension is required for discovery. Then count the threshold S(x)≥T exactly in poly(m,n)·(2^(2n/3)+2^dim W) time by evaluating one representative of every coset of K, each with multiplicity 2^dim K. This last bound only beats exhaustive search when the actual quotient is sufficiently small; there is no uniform improvement for general THR∘THR SAT, or circuit separation.

## Pair oracle and missing frequencies

For a fixed XOR mask, translating a threshold gate negates coefficients of flipped Boolean coordinates and shifts its threshold by the sum of their original coefficients. On n' Boolean variables, sum a character over assignments satisfying two threshold gates in poly(n')·2^ceil(n'/2) time: split variables, enumerate both lists of two linear scores, and sweep one coordinate with a Fenwick sum or second-coordinate range tree. The character factors across the lists, so signed counts use signed weights on each record. Threshold ties are included or excluded as specified. This also computes a product of two weighted threshold sums, by expanding the m² gate pairs. In particular it computes C(v)=sum_x S(x)S(x⊕v). The exact bit length of the finite count is O(n') before scaling by input coefficients.

Write the unnormalized Walsh coefficient F(f)=sum_x (-1)^(f·x)S(x). A mask v is a period iff 2(C(0)−C(v))=sum_x(S(x)−S(x⊕v))² equals zero. Equivalently v is orthogonal to every active frequency. Maintain a row basis of already recovered active frequencies. Test a basis of its orthocomplement using these correlations. If all basis vectors are periods, the current row span is all W. Otherwise take any nonperiod v on that basis. Some active f satisfies f·v=1; every such f is outside the current span.

## Exact energy queries

Fix the first k bits a of the desired frequency. Write x=(u,z), with u of length k. Set g_a(z)=sum_u (-1)^(a·u) S(u,z) and split v=(v_P,v_T). The Walsh transform of g_a is F(a,⋅). Orthogonality gives
```text
sum_{h : a·v_P+h·v_T=1} F(a,h)^2
  = 2^(n-k-1) [ sum_z g_a(z)^2 − (−1)^(a·v_P) sum_z g_a(z)g_a(z⊕v_T) ].
```
Indeed multiplication of a squared coefficient by (−1)^(h·v_T) corresponds to correlating at shift v_T. The bracket is a nonnegative exact zero test. At k=n, either directly evaluate the one coefficient by a signed single-gate meet-in-the-middle sum, or apply the formula with factor 1/2 to the singleton suffix. No nonzero coefficient needs separation from an approximation.

**Short prefixes, k≤n/3.** Expand either correlation of g_a using two independent k-bit prefixes u,u' and a shared (n−k)-bit suffix z. Each gate pair is an intersection of two thresholds on n+k bits, with character (−1)^(a·(u⊕u')). The second gate sees the fixed translation on z, not a condition relating z to any other independent suffix. The weighted pair oracle costs poly(m,n)·2^ceil((n+k)/2), at most poly(m,n)·2^(2n/3+O(1)). The sign weights are separable across its meet-in-the-middle split.

**Long prefixes, k≥n/3.** Compute all g_a(z) at once. Index s=min(k,ceil(n/2)) prefix variables. For each gate sort their scalar scores, with the prescribed prefix-character signs, and store signed suffix sums. Enumerate tuples of the other n−s variables. A threshold lookup gives the signed contribution of the indexed prefix choices; multiply by the character on the remaining k−s prefix choices and add into the entry for z. This costs poly(m,n)·(2^s+2^(n−s)) and an additional O(2^(n−k)) for the bracket. Since both s and n−s are at most 2n/3+O(1), this is within the claimed bound for all long prefixes, not just those up to n/2.

For each prefix bit try extending with zero and retain it iff the energy query is positive; otherwise choose one. The current energy is nonzero, so at least one choice stays nonzero. This recovers an actual active f with f·v=1. At most n such discoveries and polynomially many probes suffice. A constant nonzero coefficient at zero does not affect the row span or period space. The procedure is deterministic exact even for identically zero scores.

## Join two different quotient spaces

If a score splits as S_L+S_R, discover the two row spaces W_L,W_R separately. Their intersection has a basis extended separately to the two full bases. Evaluate each score's table on its own quotient. Group both tables by the coordinate values of the intersection basis. Within each bucket, count pairs of table entries whose scores sum to at least T by sorting and scanning. Compatibility on the intersection is sufficient: every compatible pair of label vectors is induced by exactly 2^(n−dim(W_L+W_R)) inputs, by rank-nullity. The running time is poly(m,n)·(2^(2n/3)+2^max(dim W_L,dim W_R)), even when the joint space is full. The grouping of bottom gates is given, and finding an optimal decomposition is not included.

Note the distinction from Euclidean low-input-rank restrictions: an individual threshold gate's nontrivial periods are exactly subsets of its inessential coordinates, by converting it to a monotone gate and comparing all-zero and all-one settings of the flipped coordinates. For a sum, signed cancellation or parity identities can create periods that none of the gates possess. E.g. a parity of all n bits compiles as the alternating sum of the n threshold tests [sum x_i ≥ j]. Its scalar quotient is dimension one, while every nonconstant gate in the representation uses every input bit. Whether a score period exists is different from whether its final thresholded label has a period, and finding the latter is not solved here.

## Context and verification

The underlying equivalence between low Fourier dimension and few parities is classical; see [Gopalan, O'Donnell, Servedio, Shpilka and Wimmer](https://epubs.siam.org/doi/abs/10.1137/100785429) for randomized testing and exact learning in sparse settings. The bound here exploits explicit threshold input to evaluate restricted **exact** energy with no minimum-coefficient hypothesis. No priority claim; the exact formula, algorithms and runtime are written proofs, not fully Lean-formalized.

The literal BigInt replay recovers the same row spans as the full direct Walsh transform on 48 fixtures (16,128 score values, 29 rank-deficient), compares 1,152 energy evaluations over three independent constructions, checks 137 replicated-prefix signed-dominance energies and checks 12,263 correlation values. The quotient replay checks exact compatibility, multiplicity and counts on 360 table pairs, with 60,480 literal assignments and 142 full joint spans. The Lean companion checks the local parity/filter arithmetic only.
