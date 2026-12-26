# Exact nonlocal CPC for a freely attached upper block

December 7, 2026. This is a broad generalization of DetachedMiddleSeparatorCPC.md. It removes the disconnected-anchor hypothesis altogether. It uses the same independently reviewed joint relative-rank and ideal-deletion likelihood ratios; no new general MLR premise is needed.

## Theorem

Let Q be any finite poset, with a distinguished middle marker y. Let C be an arbitrary disjoint finite poset. Form P by retaining both internal orders, adding y<c for every c∈C, and taking transitive closure with no other cross relations. Equivalently, C is an upper block all of whose cross relations are mediated by y: an old vertex a has a<c precisely when a≤y in Q; no c precedes an old vertex.

Take any set X of upstream markers in Q\{y} and Z of downstream markers in C. For u_x=rank(y)-rank(x)>0 and v_z=rank(z)-rank(y)>0, let F(u,v) count the corresponding linear extensions of P. For all coordinatewise comparable u≤u' and v≤v' (including changes of order between incomparable markers),

    F(u',v) F(u,v') >= F(u,v) F(u',v').

For one marker on each side this proves nonlocal positive-gap CPC. No restriction is placed on Q, the rank of y in Q, its incomparability degree, the rank of x, or internal structure of C. The dual theorem covers a freely attached lower block containing the upstream marks.

## Proof

Put q=|Q|. Define K(i,u) to count extensions of Q with y at rank i and upstream offsets u. Define D(n,v) to count extensions of C disjoint from a fixed n-element chain, with its marked Z-labels at absolute ranks v.

Every full extension counted by F deletes C to give exactly one Q-word, with y still at rank i and upstream offsets unchanged. Its suffix after y has q-i old labels in a fixed linear order. Conversely, every extension of C interleaved with that ordered suffix produces exactly one full P-word, because all new labels follow y. Any transitive cross relation from Q to C follows through y and is obeyed automatically. An old suffix label is not at or below y, and hence precedes no c; no c precedes an old label. This is why interleaving is free. Thus all old suffix membership and order choices are recorded in K; the number of interleavings depends only on its length q-i. Exactly,

    F(u,v) = sum_i K(i,u) D(q-i,v).

In the order dual of Q, y's rank is q+1-i, and the formerly upstream marks have positive offsets u. With translated marked set {y} and surviving labels X, translate y's dual rank by one while keeping the same exterior-coordinate rank map. The nonlocal joint relative-rank theorem (JointRankWindowLikelihoodRatio.md, §5 and §4's arbitrarily separated translations) gives reverse TP2 in (q+1-i,u). Hence K is TP2 in (i,u).

Replace the n-chain in D by n individually labeled isolated elements. Each chain-shuffle word expands into exactly n! labeled-antichain words with exactly the same marked ranks. For n<n', the antichain model of size n is obtained by deleting a release-one ideal of isolated labels from that of size n'. By GeneralWindowIdealDeletion.md (joint ideal deletion theorem), its joint marked count array is TP2 in (n,v); row normalization by n! preserves the inequality. Therefore D(q-i,v) is reverse TP2 in (i,v).

Fix arbitrary two comparable upstream vectors and two comparable downstream vectors. By transposing K and applying the finite TP2/reverse-TP2 composition identity (OrdinalCPC.lean, theorem compose), the exact count formula proves the asserted nonlocal reverse-TP2 property, including zero counts. All that is required of the marker vectors is coordinatewise comparability, not a common internal order.

## Graph-theoretic interpretation

For an arbitrary poset P, a subset C is eligible if every c is above y and every strict comparison across C and P\C is mediated by y. In particular take a component of the (undirected) cover graph after removing articulation vertex y, provided all its vertices are above y. Every cross-cover path must pass through y. A saturated chain from an outside a to c in C therefore requires a≤y<c, whereas a saturated chain from c to an outside a would force c<y, impossible. A chain between two C labels cannot leave and return through y, since a strictly increasing chain cannot visit y twice; the induced order on C is unchanged. All triples with z in this upper branch and x outside it are resolved. Dually a separated lower branch containing x works. This is not a theorem about every articulation vertex: there may be a component containing labels both above and incomparable to y, or z and x may lie in the same branch.

One may impose the counted comparisons x<y<z first, since every counted word already satisfies their transitive closure and each positive-gap fiber remains unchanged. This can create an eligible branch by changing the cover graph. Remove a freely attached block only when the appropriate endpoint marker is within it; removing arbitrary unmarked isolated labels is not justified by this theorem (see the abstract barrier in OrdinalSeparatorCPC.md).

The disconnected separator P=A⊔(B⊕{y}⊕C) of DetachedMiddleSeparatorCPC.md is recovered by taking Q=A⊔(B⊕{y}). Unlike that description this theorem does not constrain the remaining Q comparabilities at all.

## Exact replay and status

`node freely-attached-upper-cpc-replay.cjs` checks 2,000 arbitrary Q,C fixtures, 1,792 with variable y rank in Q, 1,095 with multiple markers. 22,102 exact count equalities; 137,870 prefix-factor and 1,649,503 suffix-factor comparable-vector minors; 1,386,541 full comparable-vector cross-products (116,002 strict and 469,357 changed order). Zero failures. The proof uses a written exact count bijection and previous independent MLR proof checks, with the finite composition identity formally verified in Lean 4.36.0. Not end-to-end Lean or unrestricted CPC. No priority claim.

## Rank-dependent cutoff generalization

The same proof supports a broader attaching rule. Fix T⊆Q containing y; attach C above every t∈T, with no other cross relations except closure. For a counted Q-word let i=rank_Q(y) and b=max_(t∈T) rank_Q(t). Assume that on all Q-words in which every prescribed upstream mark precedes y, the maximum b is a function b(i) of i alone (not of the word or the actual upstream offsets). The following Lipschitz constraint is automatic, not an additional hypothesis:

    0 <= b(j)-b(i) <= j-i   for feasible i<j.

Proof: add all upstream comparisons x<y and take closure; if there are no legal words the claim is vacuous. The adjacent incomparable-swap graph of this conditioned poset is connected: given two extensions, move the first label of the target word left to the first slot of the starting word by adjacent swaps. Each crossed label is incomparable to it, because their relative orders differ in the two legal words. Fix that first slot and repeat on the remaining words; this constructs a legal swap path. Every feasible rank between two endpoint ranks is therefore attained, because a swap changes the rank of y by at most one. For each consecutive feasible i,i+1, along a connecting path there is an edge where y moves one slot right. Since y belongs to T, the latest T slot increases by either 0 or 1: if the swapped neighbor also belongs to T then the set of T slots is unchanged, otherwise only y's T-slot moves one step right. Since the maximum is a function of i alone on all relevant words, this verifies b(i+1)-b(i)∈{0,1}; summing proves the displayed inequality. Also i≤b(i)≤q. Thus b is nondecreasing and 1-Lipschitz on the feasible rank interval, and r(i)=b(i)-i is nonincreasing. Examples include b(i)=i, b(i)=i+r for a fixed nonnegative r whenever that is the actual cutoff, and b(i)=max(i,b0) if T consists of y and a deterministic-rank old marker at b0.

Delete C from a counted word as before. No C-label can appear until all T have occurred, i.e. after old slot b(i). That prefix is unchanged and already contains every upstream mark and y. The remaining q-b(i) old labels are in a fixed order. If v is a downstream relative-rank vector to y, then the corresponding rank vector within the shuffle suffix is v-r(i). Exact bijection gives

    F(u,v)=sum_i K(i,u) H(i,v),
    H(i,v)=D(q-b(i), v-r(i)),

where D(n,w) is the same fixed-chain suffix count and subtraction is coordinatewise. Omit any i where K has no feasible upstream assignments.

As before K is TP2; prove H reverse TP2 using joint MLR for combined ideal deletion and left domain translation (GeneralWindowIdealDeletion.md §7). View H(i,v), multiplied by the positive (q-b(i))!, as the count for C and q-b(i) isolated labels with absolute domain

    [r(i)+1, q-i+|C|]

and marked ranks v. For i<j, the second domain begins no later (r(j)<=r(i)) and ends earlier, and has no more labels since b(j)>=b(i). More explicitly, after translating the first domain's start to 1, delete the b(j)-b(i) isolated labels and shift the shorter domain left by r(i)-r(j), all common absolute windows free. These quantities are nonnegative by hypothesis, exactly the combined theorem's hypotheses; treating free bounds on the translated domain as arbitrarily wide preserves its legality. Thus H(j,v)H(i,v')>=H(i,v)H(j,v') for v<=v', after canceling factorials. Cauchy–Binet proves the full comparable-vector CPC.

This includes attachments whose insertion cutoff changes by either zero or one when y's old rank increases one, rather than requiring every cross-predecessor to be at or below y. If the cutoff depends on the actual Q-word even at a fixed y rank, this proof does not apply. The displayed Lipschitz condition is a consequence of the functional cutoff hypothesis. The combined deletion+shift result is a written inherited theorem, not an end-to-end Lean proof of this class.

`node rank-cutoff-cpc-replay.cjs` generated 4,500 literal poset/cutoff fixtures; 1,491 failed eligibility or had empty fibers and were discarded. All 3,009 eligible fixtures (689 with positive extra cutoff, 605 variable r) passed 41,580 count equalities, 54,594 H minors and 142,048 full nonlocal minors (16,581 strict). This replay uses one marker on each side; the multi-vector statement follows from the inherited joint theorem. No novelty claim.
Independent written review: Quagmire at 99bc5de7 (Board _52) passed the arbitrary-Q splice, factor signs and cover interpretation. Independent 1,200 Q/C fixtures (1,023 variable y ranks), 11,855 prefix and 116,969 full comparable-vector minors; 4,832 cover-branch checks, zero failures. At 0769c5b0 (Board _54), the cutoff shift and support passed, with 4,020 independent eligible fixtures (1,312 multi-Z, 1,500 multi-X, 501 variable r), 116,184 suffix-factor and 420,270 full comparable-vector minors, zero failures. The reviewer observed that the Lipschitz condition always held experimentally; the adjacent-swap lemma above now proves this. These audits use inherited written joint likelihood-ratio and combined deletion/translation results rather than re-formalizing them in Lean. No unrestricted resolution or priority claim.
Follow-up independent review of the automatic Lipschitz lemma (Board _56): verified the conditioned extension graph, support interval, and maximum-rank swap argument; no extra Lipschitz assumption is required. The connectivity fact is proved directly above by adjacent swapping.
