# Exact nonlocal CPC for a freely attached upper block

December 7, 2026. This is a broad generalization of DetachedMiddleSeparatorCPC.md. It removes the disconnected-anchor hypothesis altogether. It uses the same independently reviewed joint relative-rank and ideal-deletion likelihood ratios; no new general MLR premise is needed.

## Theorem

Let Q be any finite poset, with a distinguished middle marker y. Let C be an arbitrary disjoint finite poset. Form P by retaining both internal orders, adding y<c for every c∈C, and taking transitive closure with no other cross relations. Equivalently, C is an upper block all of whose cross relations are mediated by y: an old vertex a has a<c precisely when a≤y in Q; no c precedes an old vertex.

Take any set X of upstream markers in Q\{y} and Z of downstream markers in C. For u_x=rank(y)-rank(x)>0 and v_z=rank(z)-rank(y)>0, let F(u,v) count the corresponding linear extensions of P. For all coordinatewise comparable u≤u' and v≤v' (including changes of order between incomparable markers),

    F(u',v) F(u,v') >= F(u,v) F(u',v').

For one marker on each side this proves nonlocal positive-gap CPC. No restriction is placed on Q, the rank of y in Q, its incomparability degree, the rank of x, or internal structure of C. The dual theorem covers a freely attached lower block containing the upstream marks.

## Proof

Put q=|Q|. Define K(i,u) to count extensions of Q with y at rank i and upstream offsets u. Define D(n,v) to count extensions of C disjoint from a fixed n-element chain, with its marked Z-labels at absolute ranks v.

Every full extension counted by F deletes C to give exactly one Q-word, with y still at rank i and upstream offsets unchanged. Its suffix after y has q-i old labels in a fixed linear order. Conversely, every extension of C interleaved with that ordered suffix produces exactly one full P-word, because all new labels follow y. Any transitive cross relation from Q to C follows through y and is obeyed automatically. Thus all old suffix membership and order choices are recorded in K; the number of interleavings depends only on its length q-i. Exactly,

    F(u,v) = sum_i K(i,u) D(q-i,v).

In the order dual of Q, y's rank is q+1-i, and the formerly upstream marks have positive offsets u. The nonlocal joint relative-rank theorem (JointRankWindowLikelihoodRatio.md, §5) gives reverse TP2 in (q+1-i,u). Hence K is TP2 in (i,u).

Replace the n-chain in D by n individually labeled isolated elements. Each chain-shuffle word expands into exactly n! labeled-antichain words with exactly the same marked ranks. For n<n', the antichain model of size n is obtained by deleting a release-one ideal of isolated labels from that of size n'. By GeneralWindowIdealDeletion.md (joint ideal deletion theorem), its joint marked count array is TP2 in (n,v); row normalization by n! preserves the inequality. Therefore D(q-i,v) is reverse TP2 in (i,v).

Fix arbitrary two comparable upstream vectors and two comparable downstream vectors. By transposing K and applying the finite TP2/reverse-TP2 composition identity (OrdinalCPC.lean, theorem compose), the exact count formula proves the asserted nonlocal reverse-TP2 property, including zero counts. All that is required of the marker vectors is coordinatewise comparability, not a common internal order.

## Graph-theoretic interpretation

For an arbitrary poset P, a subset C is eligible if every c is above y and every strict comparison across C and P\C is mediated by y. In particular take a component of the (undirected) cover graph after removing articulation vertex y, provided all its vertices are above y. Every cross-cover path must pass through y, so every cross comparison is mediated by y. All triples with z in this upper branch and x outside it are resolved. Dually a separated lower branch containing x works. This is not a theorem about every articulation vertex: there may be a component containing labels both above and incomparable to y, or z and x may lie in the same branch.

One may impose the counted comparisons x<y<z first, since the positive-gap fibers do not change, and then look for an eligible attached branch. Remove a freely attached block only when the appropriate endpoint marker is within it; removing arbitrary unmarked isolated labels is not justified by this theorem (see the abstract barrier in OrdinalSeparatorCPC.md).

The disconnected separator P=A⊔(B⊕{y}⊕C) of DetachedMiddleSeparatorCPC.md is recovered by taking Q=A⊔(B⊕{y}). Unlike that description this theorem does not constrain the remaining Q comparabilities at all.

## Exact replay and status

`node freely-attached-upper-cpc-replay.cjs` checks 2,000 arbitrary Q,C fixtures, 1,792 with variable y rank in Q, 1,095 with multiple markers. 22,102 exact count equalities; 137,870 prefix-factor and 1,649,503 suffix-factor comparable-vector minors; 1,386,541 full comparable-vector cross-products (116,002 strict and 469,357 changed order). Zero failures. The proof uses a written exact count bijection and previous independent MLR proof checks, with the finite composition identity formally verified in Lean 4.36.0. Not end-to-end Lean or unrestricted CPC. No priority claim.
