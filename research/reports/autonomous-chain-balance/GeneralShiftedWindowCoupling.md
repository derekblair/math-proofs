# General shifted-window coupling of uniform linear extensions

December 7, 2026. This removes the convexity hypothesis in [ConvexMarkedRankCoupling.md](ConvexMarkedRankCoupling.md). It is a written proof of a stochastic-order theorem with exact finite replay, not a resolution of the full 1/3–2/3 or cross-product conjecture. It is related to J. T. Virtanen's singleton predecessor-set coupling ([arXiv:2610.25227](https://arxiv.org/abs/2610.25227)); no literature priority is asserted.

## Theorem

Let Q be a poset with m elements. For every y let I_y=[r_y,d_y] be an interval of integer positions, allowing infinite endpoints. Consider two sets of linear extensions with constraints that each y occupies a slot in I_y:
- A occupies the consecutive slots 1,…,m;
- B occupies the consecutive slots 0,…,m−1.

Equivalently, on ordinary ranks 1,…,m, B has every specified bound shifted later by one (with in-range clipping). Assume both extension spaces are nonempty. There exists a coupling of the two uniform laws in which

    B_abs(y) ≤ A_abs(y)  simultaneously for every y.      (1)

On ordinary ranks this is B_rank(y) ≤ A_rank(y)+1, or equivalently prefix_t(A) ⊆ prefix_{t+1}(B) for every t. No restriction on the overlap of release and deadline constraints is needed.

The proof uses three new ingredients: a Hall argument for the connectivity of the constrained word graph when no interior tight interval exists; a moving-hole construction of nested starting pairs for any feasible schedules; and an exact factorization across a tight interval, allowing induction even when the word graph is disconnected. The fundamental four-case local generator is the one already analyzed in [MarkedRelativeRankCoupling.md](MarkedRelativeRankCoupling.md).

## 1. Weakly monotone windows and Hall feasibility

Replace r_y by max{r_z:z≤y}, and d_y by min{d_z:y≤z}; these are weakly nondecreasing along the order. This preserves BOTH constrained extension spaces. Indeed, if z≤y then its position is no later than y's, and similarly for upper bounds. It is important that the propagation is weak, not that one adds a strict rank step at every relation.

On ANY consecutive slot interval J of size |Q| (or indeed any ordered collection of that many slots), a matching of labels to distinct allowed slots exists iff a valid extension assignment exists. For the nontrivial direction, pick a fixed reference linear extension of Q. From an allowed matching, if x<y have the wrong relative order, exchange their positions. This stays allowed: r_x≤r_y, so x can move to y's earlier admissible slot, and d_x≤d_y, so y can move to x's later admissible slot. Every other bound is unchanged. The inversion count relative to the reference total order strictly drops under swapping an inverted pair. Thus this terminates at a valid linear extension. In particular Hall's matching criterion can be used for existence.

The same sorting argument works with a prescribed prefix of distinct pairwise incomparable minimal elements already matched to the first slots: no comparable inversion involves those elements, so they stay fixed.

## 2. Connectivity without interior tight intervals

Consider one nonempty constrained word space on [1,m], with weakly monotone windows clipped to that domain. Call [a,b] INTERIOR TIGHT if 1<a≤b<m and exactly b−a+1 labels have their entire nonempty clipped windows contained in [a,b]. Feasibility implies that no interval contains more such labels than its length.

**Lemma.** In the absence of an interior tight interval, the graph of extensions joined by legal adjacent transpositions is connected.

Proof by induction on m (trivial for m≤1). For each possible first label x, the fiber with first label x is the constrained word space of Q−x on slots [2,m]. The inherited windows clipped to [2,m] are still weakly monotone, and no interior tight interval can appear: an interior interval [a,b] of the suffix has a≥3 and b<m, so a window clipped to [2,m] lies wholly in [a,b] exactly when its raw bounds satisfy r≥a and d≤b; the same condition characterizes containment after clipping to [1,m]. The original first label has an admissible slot 1 and cannot have its window wholly in that interval. By induction each first-label fiber is connected.

We exhibit a hub z linking all first-label fibers. Take z among labels released by slot 1 with smallest deadline, ties broken by a fixed reference linear extension. If u<z then r_u≤r_z≤1 and d_u≤d_z, and u comes earlier in the reference order; this contradicts the selection rule. Thus z is minimal.

It can occupy slot 1: take any feasible assignment whose first label is x. If x≠z and z currently occupies slot j, exchange x and z as a MATCHING move (not necessarily an extension move). Both windows remain satisfied: x is released by 1; z is released by 1; d_x≥d_z≥j. Sort inverted comparable pairs as in Section 1, keeping minimal z first.

Now fix any feasible first label x≠z, so x and z are incomparable minima and d_z≥2. Suppose no matching has x in slot 1 and z in slot 2. In the suffix after x, a matching exists on slots [2,m]; deleting label z and slot 2 therefore yields, by Hall, a deficient subset T of the remaining labels. More explicitly, if V is the union of their admissible slots in [2,m], then |V|≥|T|, but |V−{2}|<|T|. Hence 2∈V and |V|=|T|.

Because every allowed window is a nonempty integer interval, V decomposes into disjoint maximal integer intervals and every T label belongs to one such component. In the feasible suffix, the number of labels in each component cannot exceed its length. Equality of the total forces equality in EVERY component. In particular the component containing 2 is [2,b], with exactly b−1 labels T'. Since T excludes both x and z, b≤m−1.

If all T' labels had original releases at least 2, their original clipped windows would be entirely in [2,b]. This would be an interior tight interval of the original instance, contrary to hypothesis. Thus some t∈T' is released by 1 and has deadline 2≤d_t≤b (its suffix window is nonempty). By the choice of z, d_z≤d_t≤b. But in the nonempty suffix after x the label z also has its entire clipped window contained in [2,b]. Together with the b−1 labels T' this is impossible. This contradiction proves there is a matching with x,z at slots 1,2.

Sort comparable inversions preserving the two minimal fixed labels; this gives a valid extension with prefix x,z. Their adjacent swap gives a valid extension with prefix z,x: x is released by slot 1 and d_x≥d_z≥2; z is released by slot 1 and can move earlier. Thus every feasible first-label fiber has an edge to the z fiber. Together with their internal connectivity this proves the lemma. The argument holds for any translated slot domain by renumbering.

## 3. A nested starting pair without any connectivity hypothesis

Start with ANY feasible A-word assigned to 1,…,m; let slot 0 be a hole. The current labels occupy every slot of 0,…,m except one hole h. If h<m, choose the earliest occupied slot j>h whose label y is released by h. Such a slot exists: otherwise all m−h labels occupying slots >h would themselves require a slot >h, but the feasible B-domain 0,…,m−1 has only m−1−h such slots.

Move y from j to h, leaving a hole at j. Its deadline is still satisfied since we moved earlier. Every label between h and j is incomparable with y: a predecessor of y is released no later than y by weak monotonicity and would have been an earlier eligible candidate; a successor cannot currently occur before y in a valid extension. Thus the new word respects precedence. Iterate; the hole strictly increases until it reaches m. The final word is feasible in 0,…,m−1 and every label has only moved earlier. This constructs a nested pair starting from every A-word. (The symmetric reversed argument starts from every B-word.) This is only a support construction, not a claim that the deterministic map preserves uniformity.

## 4. Coupling when both word graphs are connected

Each legal adjacent swap has unit continuous-time rate. The graph in each marginal is symmetric; by connectivity its unique stationary measure is uniform. On pairs with prefix inclusion, the four-case local generator in the previous reports applies verbatim. Align the A swap index i with B's ordinary rank index i+1: both exchange labels in the SAME absolute slot pair i,i+1. In the common-common case legality is identical. In the common-extra case the old extra label d appears by absolute slot i−1 in B, so its earlier move in A respects release; the other label's deadline is ensured by the paired B move. In the extra-common case the new extra e appears strictly after absolute slot i+1 in A, so its later move in B respects deadline; b's release is ensured by the paired A move. Opposite orders give incomparability. In the extra-extra case use separate legal moves. The first B swap and last A swap are unpaired and safe. These cases are the same inclusion identities already proved for complete word swaps in ReleaseWordCoupling.md; the absolute indexing makes heterogeneous window legality immediate.

Section 3 ensures the joint nested space is nonempty. The joint generator preserves it and projects exactly to the two prescribed marginal generators. A finite closed state space has a stationary law; its projections are stationary and hence uniform. The joint chain need not be irreducible. This proves (1) if both marginal word graphs have no interior tight interval, by Section 2.

## 5. Removing a tight interval: exact product factorization

Prove the full theorem by induction on m, handling the connected case as above. If either space has an interior tight interval [a,b] in ABSOLUTE coordinates, it lies in their common slot region [1,m−1]: the interior of the A domain is [2,m−1], and of the B domain is [1,m−2].

Let T consist of the b−a+1 labels whose clipped windows are entirely contained in [a,b] in that space. All tightness tests use the weakly propagated windows of Section 1. Since the interval is strictly interior, a clipped start ≥a forces the raw start ≥a and a clipped end ≤b forces the raw end ≤b; each such original absolute window itself is contained in [a,b]. Therefore T occupies ALL slots of [a,b] in BOTH spaces, and no exterior label may occupy them. This is a genuinely common fixed block even if it touches a boundary in the other domain.

For each outside y, tighten its absolute deadline to a−1 if y precedes any member of T, and raise its absolute release to b+1 if y succeeds any member of T. If both happened no feasible word could exist, so the simultaneous feasibility assumption rules out that case. Every cross-poset relation is then imposed completely by the appropriate side of the block; within the block and within the exterior keep the induced posets.

Delete T and its t=b−a+1 slots. Use the common increasing compression c of the integer line minus [a,b]: c(j)=j for j<a, c(j)=j−t for j>b. The exterior domains become [1,m−t] and [0,m−t−1]. The image of any allowed absolute window minus the deleted block is an integer interval (its remaining points form an interval after compression). Explicitly a release in [a,b] maps to a=c(b+1), and a deadline in [a,b] maps to a−1=c(a−1); bounds above b decrease by t and bounds below a stay unchanged. An exterior window lying entirely in [a,b] would leave no available slot and is excluded by original feasibility. Infinite endpoints are harmless. Thus both exterior laws have the SAME compressed absolute windows and poset; reapply weak propagation (Section 1) before the recursive use of the theorem, preserving both spaces. Their feasibility follows from projecting original extensions.

Each original extension is uniquely identified by a pair consisting of:
- an ordered assignment of T to the fixed absolute slots [a,b] respecting induced precedence and its own windows; and
- an exterior extension in its compressed domain with the tightened, compressed windows.

Conversely every such pair gives an original extension, because the cross relations are exactly enforced by the side bounds. This is a bijective Cartesian-product factorization separately for each marginal, with the SAME internal word space for T. The uniform original law is consequently the independent product of uniform internal and exterior laws.

By induction couple the exterior assignments in coordinatewise absolute order. Use a common independent uniform internal assignment for T. Expand exterior slots by the common increasing inverse c^{-1}; it preserves coordinatewise order, while the internal slot assignment is identical. The resulting two product marginals are uniform on the original spaces and satisfy (1). The recursion strictly reduces m, completing the proof for arbitrary heterogeneous windows.

## 6. Arbitrary marked sets (no convexity assumption)

Let P have n labels and S={x_1,…,x_s} be ANY specified marked subset in a fixed feasible order. Fix ranks k_1<…<k_s and compare with k_1+1,…,k_s+1, assuming both have extensions. Delete S, regard Q=P−S as an induced poset, and write p_j=k_j−j for each exterior cutoff. For y∉S impose deadline min{p_j:y<x_j} if there is such a marker, release max{p_i+1:x_i<y} if there is such a marker, with absent sides free. These may BOTH be present, unlike the earlier convex theorem. The residual extensions correspond bijectively to the marked-rank fibers. All specified bounds shift by exactly one, so their absolute constraints are common when the second slots are numbered from 0 rather than 1. Apply the theorem, obtaining exterior ranks B(y)≤A(y)+1.

Reinsert the marked labels successively in the fixed original order. At each insertion, the first inserts at cutoff k_j−1 and the second at k_j. The elementary inequality for inserting into a rank word, iterated in [ConvexMarkedRankCoupling.lean](ConvexMarkedRankCoupling.lean), preserves the upper rank bound under every insertion. Hence uniform conditioned extensions F,F' have

    F'(x_j)=F(x_j)+1 (all markers),
    F'(y)≤F(y)+1 (all exterior labels).

In particular the entire vector (F(y)−F(x_j))_{y∉S,j∈[s]} is monotone in the multivariate usual stochastic order under translation of the rank vector, with no convexity, antichain, or width assumption. The predecessor-set and relative-rank comparisons for a singleton, and the previously reviewed convex theorem, are strict special cases.

### Feasible translations have no holes

In fact feasible translations form an interval for arbitrary common absolute rank windows, not just marked-rank fibers. Suppose domains J_c=[c,c+m−1] at c=c_0 and c=c_1 both admit an extension. For any subset T of labels, decompose the union of its fixed absolute windows into disjoint maximal integer intervals H_1,…,H_l. Each component contains the entire window of some label of T and must intersect both feasible domains. Hence it intersects every intermediate domain. On the intermediate range its intersection cardinality with J_c is

    |[a,b] ∩ J_c| = min(b,c+m−1) − max(a,c) + 1,

which is concave in c (minimum of affine functions minus maximum of affine functions). Infinite endpoints work by omitting the corresponding bound. Sum over components: the union of all allowed slots for T has concave cardinality as the domain translates between c_0 and c_1. Since Hall's inequalities hold at the endpoints, they hold at every intervening integer c. Monotone-window sorting from Section 1 turns each matching into a valid extension. Thus for any two feasible translated domains, all intermediate domains are feasible.

Glue the adjacent couplings from the theorem to obtain joint stochastic order in absolute coordinates for any domain translation, and in particular across all feasible translations of an arbitrary marked rank vector. Fixing the marked order and spacings gives the same nonpositive covariance conclusion as the singleton theorem for increasing functions of the common marked position and increasing functions of the joint relative ranks.

Classical multiple-fixed-element Stanley inequalities, including mixed-volume technology, are treated in Chan and Pak, [Equality cases of the Alexandrov–Fenchel inequality are not in the polynomial hierarchy](https://doi.org/10.1017/fmp.2024.20), and the survey [Linear extensions of finite posets](https://arxiv.org/abs/2311.02743). This Hall argument is not a priority claim for log-concavity or feasible support.

## 7. Exact replay and verification scope

`node general-shifted-window-replay.cjs` uses literal valid permutations, graph BFS, exact product reconstruction, and all local nested-state destinations on 22,000 random DAG/window fixtures (order 2–8, including overlapping deadlines and releases):
- 9,299 nonempty paired fixtures including recursive subinstances; 8,605 terminal pairs with 17,210 connectedness checks and 17,496 hub-first-link checks.
- 694 exact tight-block reductions, 29,434 explicitly reconstructed product assignments; maximum recursion depth two.
- 235,410 constructive nested starts from every tested A-word, 1,390,248 literal hole moves.
- 4,547,709 nested leaf word pairs, 26,965,657 aligned swap-index checks, 3,925,030 unpaired initial B moves. All checks passed.

`node arbitrary-marked-flow-replay.cjs` constructs literal original-poset rank fibers and checks uniform-marginal feasibility by integer max-flow, independently of the local swap implementation. On 6,000 random posets and marked subsets: 89,340 feasible adjacent translations, including 5,059 nonconvex pairs, all coupled; 143,808 spacing classes without support gaps; 29,334 classical log-concavity checks, all pass. 1,268 high-product-size pairs were skipped by the max-flow budget, not recorded as passes. A further exhaustive test `general-window-exhaustive-replay.cjs` examines all naturally ordered DAG masks through m=4 and all finite intervals within the union of the two slot domains (weakly monotone after filtering). 3,248,075 profiles inspected, 503,476 nonempty individual word spaces, 337,094 no-interior-tight connectivity checks, 11,018 disconnected spaces with an actual tight interval, and 102,692 nonempty paired exact max-flows. Zero violations. Earlier independent experiments also found no nonconvex failures. The theorem now treats such cases by exact product factorization rather than assuming the false general adjacent-swap connectivity statement.

Lean checks for the repeated reinsertion and local inclusion/shifted-legality arithmetic are in ConvexMarkedRankCoupling.lean and ReleaseWordCoupling.lean. GeneralWindowCoupling.lean independently kernel-checks the inverse compression identities, increasing expansion, valid mapped-slot exchange, moving-hole capacity arithmetic, and shifted-window comparison (Lean 4.36.0; only standard propext, Quot.sound, Classical.choice). The new Hall lemma, finite stationary projection and tight-block induction are written mathematics, not fully formalized yet. The unrestricted marked-set stochastic-order theorem passed independent agent proof review at 80906428 (Quagmire). Two independent Python/networkx audit batches reported respectively 4,450 and 4,762 feasible paired window fixtures, 8,137 and 9,264 no-interior-tight connectedness tests, with no failures; 763 and 273 tight-block factorization checks passed; the second batch explicitly reported 4,658 exact max-flow checks, all feasible. The peer reviewed Hall hub and block factorization, not an end-to-end Lean proof. The wording clarifications were incorporated. A related elementary log-concavity consequence, including the exact criterion for zero same-word overlap, is proved in [ShiftedWindowLogConcavity.md](ShiftedWindowLogConcavity.md). The assumption of consecutive domains is essential for a general comparison of differing slot sets: for two incomparable labels x,y with y allowed in [1,2] and x free, right domain {1,3} forces y=1, while left domain {1,2} allows y=2 with probability 1/2. Thus a coordinatewise stochastic order for arbitrary coordinatewise-ordered slot sets is false. It does not establish the full 1/3–2/3 conjecture, the cross-product conjecture, or a novelty claim.

Independent second proof of the connectivity lemma: an authenticated interactive Gemini 4 Neon XHigh session, prompted only with the public abstract connectivity question, returned an alternative Hall/first-fiber induction. It first factors any tight proper prefix or suffix, reduces to a space with no proper tight interval, and then takes as hub a minimal released label from the earliest deficit-one prefix (or any feasible first label if none). The Hall capacity checks for removing two first labels produce the star of first-fiber edges. This is independent corroboration of Section 2, not review of the complete theorem or a Lean certification.
