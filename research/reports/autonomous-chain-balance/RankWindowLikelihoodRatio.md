# Likelihood-ratio order for shifted rank windows and endpoint-anchor cross-product inequalities

December 7, 2026. A consequence of the independently reviewed [GeneralShiftedWindowCoupling.md](GeneralShiftedWindowCoupling.md): the marginal rank comparison in two translated constrained word spaces strengthens from stochastic order to **monotone likelihood-ratio order**. This proves the exact Brightwell–Felsner–Trotter cross-product inequality for arbitrary-width posets with a global minimum as the first anchor (or global maximum as the last anchor), and additionally a first or last anchor with a constant insertion window (including isolated anchors). It also gives a more general family conditional on multiple marked spacings. This is a substantial restricted CPC theorem, not the unrestricted CPC or 1/3–2/3 conjecture. Related prior work: [Chan–Pak–Panova, On the cross-product conjecture for the number of linear extensions](https://arxiv.org/abs/2306.09240), [width-two theorem](https://arxiv.org/abs/2104.09009), and [Virtanen's single-mark prefix coupling](https://arxiv.org/abs/2610.25227). No literature priority claim.

## 1. The general one-coordinate likelihood-ratio theorem

Let Q have m labels and fixed absolute integer intervals [r_y,d_y] (possibly infinite ends). Assume there are valid extensions on both slot domains A=[1,m] and B=[0,m−1]. Use the same weakly propagated windows in both. For a distinguished label x let A_t and B_t count valid extensions assigning x absolute slot t in the respective domains, zero outside their domains. Then, for every integer a<b,

    A_b B_a ≥ A_a B_b.                       (MLR)

Thus the uniform marginal of x on A is later in the usual likelihood-ratio order than its marginal on B, strictly stronger than the one-coordinate stochastic order already established. No comparable/convex/width restriction on Q or windows.

### Conditional coupling at a common absolute slot

For any t with A_t,B_t>0, condition the respective uniform laws on x occupying t. Remove x. Tighten a surviving label's deadline to t−1 if it precedes x, or release to t+1 if it succeeds x; these bounds are identical in both domains. The surviving slots form the two sets A−{t}, B−{t}. In their union [0,m]−{t}, the sets are the rightmost and leftmost m−1 consecutive slots respectively. Relabel this ordered union increasingly by 0,…,m−1. The image of any allowed interval intersected with the ordered union is still an interval, and all induced order constraints are unchanged. Reapply weak precedence propagation to the relabeled common windows (without clipping separately to either domain). Apply the FULL general shifted-window coupling on m−1 labels, including its tight-block cases, and invert the increasing slot map. Therefore the two **conditional** laws couple with

    B_abs(y) ≤ A_abs(y) for every y≠x,

while the conditioned x remains at the same absolute position t. This step is valid even when there are pre-existing fixed ranks or heterogeneous windows.

### Adjacent-swap transition ratios

For each of A and B separately, write p^+_J(t) for the probability, conditional on x occupying t, that x may swap one position right (with the label at t+1), and p^-_J(t+1) for the probability conditional on x occupying t+1 that it may swap left. Suppose all four fibers at t,t+1 in A,B are nonempty; in particular t,t+1 are common absolute slots and x's own window permits both.

To swap right from x=t, the neighbor v at t+1 must be incomparable with x and released by t. The BAD labels are precisely successors of x or labels with r_v>t, as far as that neighbor is concerned; a predecessor cannot appear after x. EVERY bad label is forbidden from occupying absolute slots ≤t in the two conditional laws, either by precedence to x or its release. If the A-word has a bad label at t+1, the conditional coupling puts the same label in B at a slot ≤t+1, necessarily t+1. Thus the bad event for A implies the bad event for B, and

    p^+_B(t) ≤ p^+_A(t).                    (1)

To swap left from x=t+1, the neighbor v at t must be incomparable with x and have d_v≥t+1. The BAD labels are predecessors of x or labels with d_v<t+1. EVERY bad label is forbidden from occupying slots ≥t+1 by precedence or deadline. If the B-word has such a label at t, the conditional coupling puts it in A at a slot ≥t, necessarily t. Thus

    p^-_A(t+1) ≤ p^-_B(t+1).                (2)

No independence of the two conditional laws is invoked, and the couplings at t and t+1 need not be the same joint law.

Adjacent transposition is a bijection between extensions in each right-swap event and the corresponding left-swap event. Consequently

    A_t p^+_A(t) = A_{t+1} p^-_A(t+1),
    B_t p^+_B(t) = B_{t+1} p^-_B(t+1).      (3)

When all four swap probabilities are positive, (1)–(3) give

    A_{t+1}/A_t ≥ B_{t+1}/B_t.

Equivalently A_{t+1} B_t ≥ A_t B_{t+1}. The positivity restriction is handled next rather than silently dividing by zero.

### Tight-block induction and support

Induct on m; m≤1 immediate. If either marginal word graph has an interior tight interval of the weakly propagated windows, it gives a fixed common absolute block T in BOTH domains by the main theorem. Its slots lie within [1,m−1], never including 0 or m. Factor the uniform laws into common independent internal law and compressed outside law. If x∈T, the two rank distributions of x are identical (so all the cross-products are equal after normalizing). If x∉T, apply induction to the compressed exterior on the two consecutive translated domains, after re-propagating windows, and expand slots by the common increasing inverse. An increasing relabeling preserves all likelihood-ratio cross-products; positions in the removed block have zero counts in both. This handles every tight-block case.

Otherwise the two marginal adjacent-swap graphs are connected by the Hall connectivity lemma. In each space the possible absolute slots of x form an integer interval (on any path joining extreme positions, x changes by at most one at each legal swap). For two adjacent feasible positions, at least one swap of x across those positions exists on such a path, so both probabilities in (3) are positive.

The unrestricted stochastic-order theorem gives min support(B)≤min support(A) and max support(B)≤max support(A). In a cross-product (MLR) the only nontrivial case has A_a B_b>0. Since a<b and both supports are intervals with ordered endpoints, every t∈[a,b] then lies in both supports. All adjacent ratios compare by (1)–(3), so multiply them to obtain A_b/A_a≥B_b/B_a. This proves (MLR).

## 2. Arbitrary marked subsets and relative rank likelihood ratios

In any poset P, specify an arbitrary marked subset S=(x_1,…,x_s) in a fixed feasible order and original ranks k_1<…<k_s, and compare to the translated ranks k_1+1,…,k_s+1. Delete S as in Section 6 of GeneralShiftedWindowCoupling.md. The exterior poset has identical absolute windows on slots 1,…,m versus 0,…,m−1. Apply (MLR) to any one exterior label y.

For every marker x_j its relative rank difference F(y)−F(x_j) is the SAME strictly increasing function of exterior absolute rank in both schedules. To see this, note that an unmarked exterior absolute position a in the second word corresponds to ordinary exterior position a+1. Reinsertion of the shifted markers gives its original position exactly one more than the original position corresponding to a in the first word, whenever both positions exist. More explicitly, if p_i=k_i−i is the count of unmarked slots before marker i, the common function is

    g_j(a)=a + #{i:p_i<a} − k_j.

The second schedule releases its markers after p_i+1 unmarked slots; the exterior ordinary rank a+1 satisfies p_i+1<a+1 iff p_i<a, and subtraction of k_j+1 cancels the extra unit. The function is strictly increasing on all integer a, including boundary values a=0 or a=m. Hence the conditional distribution of each relative rank gap is nonincreasing in the marked translation, in the likelihood-ratio order, not merely stochastic order. Fixed rank spacings of other marks need not be convex.

If C(k,l) counts extensions with a fixed marked rank vector k and gap F(y)−F(x_j)=l, this gives, for a<b,

    C(k,b) C(k+1,a) ≥ C(k,a) C(k+1,b),

where k+1 denotes translation of the whole marked vector. Zeros are included. The theorem also remains true conditional on additional absolute exterior rank windows if those common absolute windows obey the shift setup. It does not compare arbitrary independent changes of the marked rank vector.

## 3. Exact cross-product conjecture with a global endpoint anchor

Standard CPC asks, for three distinct marked labels x,y,z, with F(k,l) counting linear extensions in which rank(y)−rank(x)=k, rank(z)−rank(y)=l,

    F(k+1,l) F(k,l+1) ≥ F(k,l) F(k+1,l+1)   (k,l≥1).

If x is a global minimum of P, every extension places x first. Remove x. The counts F(k,l) are now literal counts of extensions of P−x with y at absolute original rank k (one-based in the smaller poset) and z−y relative rank l. Apply the singleton instance of Section 2, with marked label y and exterior label z, taking a=l, b=l+1. It gives precisely the desired cross-product inequality, for arbitrary width and all k,l. If z is a global maximum, apply the dual argument with x,z exchanged; CPC is symmetric under exchanging the gap coordinates. The same reasoning proves the restricted count statement conditional on x at rank 1 even if x is only a minimal element, or conditional on z last.

This does NOT prove CPC after summing over the unknown rank of a non-global anchor x. Conditional comparison with x fixed at an interior rank is not a direct application of the common-window-shift theorem (its constraints remain fixed in original rather than translated coordinates). Indeed the unrestricted signed-gap version of that conditional assertion is false: take four labels z,y,x,w, the sole relation z<y, and pin x to rank 2. Conditional y=3 there is exactly one word z,x,y,w and z−y=−2. Conditional y=4 the two words z,x,w,y and w,x,z,y give gaps −3 and −1. Thus the lower-tail probability at −2 falls from 1 to 1/2 when y moves later, violating stochastic monotonicity. This is not a counterexample to positive-gap CPC; the positive-gap fixed-interior-anchor case remains unproved. We do not claim the general conjecture or its false generalized signed-gap variant. The endpoint anchor is a genuine exact special case, not a numerical bound.

## 4. Exact CPC with an isolated first or last anchor

A different restricted class follows from the same theorem: x may be an isolated element, rather than a global minimum. Remove this isolated x and call the remaining poset Q. For an extension of Q with y at original rank i and z at rank i+l (l≥1), there is exactly one insertion of x yielding y−x=k, namely original insertion rank i+1−k, and it exists iff i≥k. Since x is inserted before y, the z−y gap remains l. Thus if C(i,l) is the two-marker rank-gap count in Q,

    F(k,l) = sum_{i≥k} C(i,l).

The single-mark instance of (MLR) orders the entire signed gap distribution as the conditioned rank i of y increases. The feasible ranks i of y form an interval, so the likelihood-ratio order compares any two nonempty rows by transitivity. For clarity, transitivity on finite ordered support with zeros follows directly for nonempty rows f,g,h (here feasible y ranks form an interval): if f≤lr g≤lr h and the right-hand product f(b)h(a) for a<b is positive, both g(a),g(b) must be positive. Otherwise if g(a)=0, g≤lr h forces no support of g above a and f≤lr g then contradicts f(b)>0; if g(b)=0, f≤lr g forces no support of g below b and g≤lr h contradicts h(a)>0. Multiply the two cross-products and cancel. Zero right-hand products require no argument.

Consequently C(i,l) C(k,l+1) ≥ C(k,l) C(i,l+1) for i>k, with empty rows contributing zero. Expanding the tail sums now gives

    F(k+1,l) F(k,l+1) − F(k,l) F(k+1,l+1)
      = sum_{i>k}[C(i,l) C(k,l+1) − C(k,l) C(i,l+1)] ≥ 0.

This proves exact CPC for an isolated first anchor x, and by duality for an isolated last anchor z. Unlike the global-endpoint case this includes summation over many possible anchor positions, but the isolated-label insertion makes the weights a simple tail sum. Arbitrary non-isolated anchor insertion has extra order-dependent restrictions and is not covered.

`node isolated-anchor-cpc-replay.cjs` exactly checked 10,000 random Q posets (3–9 elements): 169,256 tail-sum CPC identities, 38,598 strict, and 764,954 nonlocal two-row summands, all nonnegative and equal to the stated expansion.

## 5. Generalization: constant insertion-window anchor

Let x be a first anchor such that, for every extension of Q=P−x, the exact allowable insertion slots for x form the SAME integer interval [a,b]. The interval need not be a singleton and x need not be isolated. This occurs, for instance, if Q is an ordinal sum A ⊕ M ⊕ B, all A precedes x, all B succeeds x, and x is incomparable with M; then [a,b]=[|A|+1,|A|+|M|+1]. Empty blocks are permitted.

In Q the same insertion calculation gives

    F(k,l)=sum_{i=k+a−1}^{k+b−1} C(i,l),

where C is the two-marker rank-gap matrix of Q (zero outside its range). All rows of C are ordered by the nonlocal likelihood-ratio inequality from Section 4. Sliding sums preserve this cross-product property: write L=C(k+a−1,·), H=C(k+b,·), M as the sum of common rows in between. The old row sum is L+M and the new row sum M+H (if a=b the common sum is zero). For gap values l<l', the difference of the cross-products expands into

    [M(l)L(l')−L(l)M(l')]
    +[H(l)M(l')−M(l)H(l')]
    +[H(l)L(l')−L(l)H(l')],

each term nonnegative by summing the pairwise ordered-row inequalities. Equivalently the fixed moving interval kernel K(k,i)=1[k+a−1≤i≤k+b−1] is TP2 (both interval endpoints increase with k), while C is reverse-TP2. Cauchy–Binet for 2×2 minors proves the nonlocal cross-product for every k<k' and l<l'. More generally any factorization F=K C with nonnegative TP2 insertion-weight kernel K independent of l yields the same conclusion; proving such a factorization for order-dependent insertion constraints remains open. This proves exact CPC for constant insertion-window first anchors, and dually for last anchors. It includes global and isolated anchors, and permits genuine multi-position anchors with predecessor and successor constraints.

A related automatic-order case: if x is minimal and every successor of x is y or z, or lies above y or z in Q, then its relations are redundant in every counted extension with x<y<z. Isolating x does not change F(k,l) for k,l≥1, and the isolated-anchor theorem applies. The dual statement holds for z maximal with all predecessors below the earlier markers. No claim is made for arbitrary nonconstant, order-dependent insertion windows.

`node constant-insertion-anchor-cpc-replay.cjs`: 5,760 randomly generated qualifying instances, including 2,272 with genuinely nontrivial constant insertion intervals other than the full interval. Literal full-poset counts agreed with the sliding-sum formula in every instance; 156,142 exact CPC comparisons, 10,013 strict, no failures.

## 6. Exact replay

`node shifted-window-rank-mlr-replay.cjs`:
- 21,822 feasible random heterogeneous-window pairs (orders 2–8), including 1,662 instances with an interior tight block.
- 1,679,661 rank cross-products, 572,749 strict, zero violations.
- 110,793 common adjacent rank-fiber pairs, 221,586 checked conditional swap-probability inequalities, all pass. In this sample all these adjacent swap counts were positive; the tight-block induction remains necessary for the proof rather than assuming general graph connectivity.
- 188,570 common rank fibers.
- Independent literal anchored CPC check on 6,000 random ordinary posets: 56,176 cross-products, 13,009 strict, zero failures.

The proof relies on the independently reviewed whole-word shifted-window coupling and tight-block factorization; it is written mathematics, not an end-to-end Lean certification. RankWindowMLR.lean kernel-checks the adjacent cross-product ratio algebra, composition, forced bad-neighbor pinning, and marker cutoff shift (Lean 4.36, only standard axioms). Full unanchored CPC and 1/3–2/3 remain open.

Independent proof review at fde8b000 passed twice (Quagmire): conditional slot reduction, bad-neighbor comparisons, swap bijection, positivity/tight-block induction, and global endpoint-anchor CPC checked. Independent Python replay: first batch 3,000 globally anchored posets, 324,442 nonzero cross-products, 205,422 strict; second batch 406 heterogeneous-window pairs, 18,650 cross products, 482 swap probability comparisons, and 1,500 globally anchored posets with 1,210,826 literal cross-products, 110,229 strict. No failures. The common-window re-propagation and boundary wording are explicit. Reviewer did not audit the subsequent constant-window/isolated extensions in this initial review. No priority claim; the full CPC remains open.

Independent review of Sections 4–5 at f70ab325 (Quagmire): LR transitivity with zeros, literal insertion count, tail and sliding-sum expansion, ordinal-sum examples and automatic-order redundancy all PASS. Independent enumeration 3,953 isolated or ordinal-sum constant-window instances, 7,985 adjacent comparisons (6,531 strict), 31,990 nonlocal comparisons, zero failures. Reviewer suggested the explicit TP2 kernel formulation, incorporated above. This does not settle order-dependent insertion windows.
