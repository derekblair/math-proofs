# Conditional-anchor frontiers for the cross-product conjecture

December 7, 2026. The reviewed [RankWindowLikelihoodRatio.md](RankWindowLikelihoodRatio.md) proves CPC for constant insertion-window endpoint anchors, and [JointRankWindowLikelihoodRatio.md](JointRankWindowLikelihoodRatio.md) gives pointwise joint rank ratios under domain translation. This note records exact obstructions to extending those proofs by naively conditioning an interior anchor. It is NOT a counterexample to the unrestricted Brightwell–Felsner–Trotter CPC.

## 1. Conditioning the middle rank destroys CPC, even for adjacent positive gaps

Take the seven-label poset with covers

    0<2<4,  0<5,  1<3<6.

Marked triple x=2, y=4, z=6. Condition y to original rank 4. The four adjacent positive-gap counts F_y(k,l), k∈{1,2}, l∈{2,3}, are

| | l=2 | l=3 |
|---|---:|---:|
| k=1 | 2 | 5 |
| k=2 | 1 | 3 |

Literal words by (rank x,rank z):
- (2,6): 0214365.
- (2,7): 0214356, 0214536, 0254136.
- (3,6): 0124365, 1024365.
- (3,7): 0124356, 0124536, 0524136, 1024356, 1024536.

The required CPC determinant is 1·5−2·3=−1. Thus a proof that tries to establish CPC on each fixed-middle-rank slice and then sum cannot work. In the original UNCONDITIONED poset the same four counts are 8,6,6,3 respectively, and determinant is 6·6−8·3=12>0. This is a precise conditional obstruction, not a claim against CPC. [WindowDeletionBarriers.lean](WindowDeletionBarriers.lean) kernel-checks all eight counts by permutation enumeration and the inequalities.

## 2. Fixed-earlier-marker prefix inclusion: the cutoff matters

The following stronger form of the whole-word coupling is false. Pin an earlier mark x to a fixed rank, move later mark y one slot later, and require prefix_t(A)⊆prefix_{t+1}(B) for ALL t at or after x's rank.

Counterexample on five labels, covers 1<3<4 and 0<4, x=1 fixed rank2, y=4 at rank4 versus5. The first fiber has just 01342; the second has four extensions:

    01234, 01324, 21034, 21304.

At t=2 the first prefix contains {0,1}; the second extension 21304 has prefix3={1,2,3}, so no uniform coupling can satisfy the inclusion. This is a one-fiber obstruction.

A WEAKER conjecture survived a separate exact test: with only one later moving mark y, perhaps prefix inclusion is possible at y's own before-cut (not at all earlier cuts). 271,127 feasible weighted prefix-set max-flows from random posets of orders 4–9 all passed. A separate full-word tail-flow test requiring all cuts from the before-y cutoff onward passed 111,762 feasible cases, with 20,496 oversized word-product instances skipped. This is numerical evidence, no theorem.

If the before-y inclusion coupling were proved, it would immediately lift to a whole-tail coupling: condition on the two nested prefix sets, then the later suffix is the earlier suffix minus a single minimal label d. The suffix marginal laws are uniform given their own prefix sets, since all pinned earlier marks are in the prefixes. Apply the minimal-deletion coupling to the suffix pair and glue. In particular all labels forced after y have earlier relative ranks as y moves later, conditional on the earlier pinned mark.

However one cannot simply strengthen that conjecture to arbitrary translated groups of later markers. See next section.

## 3. Before-y inclusion fails when a second later mark translates with y

Seven labels with covers

    1<3,  0<5,  3<5,  4<5,  5<6,

marks x=1 fixed rank2, y=0, z=6, with gap z−y=3. Compare y,z at (3,6) and (4,7). The earlier fiber has exactly one extension, whose before-y prefix is {1,4}. The later fiber has five extensions; its prefix-set counts are

    {1,2,3}:1,   {1,2,4}:2,   {1,3,4}:2.

The first later prefix does not contain 4. Thus the before-y inclusion coupling fails with probability 1/5 in the later marginal. This does NOT disprove conditional positive-gap CPC, but rules out deriving it from a blanket conditional tail coupling after pinning the compared z-gap.

The need to translate both y,z together arises naturally in the likelihood-ratio swap argument: conditioning z at a common relative gap would require just such a group coupling. Consequently the proof of endpoint-anchor CPC cannot be transplanted directly to an interior fixed earlier anchor.

## 4. Even the separate good-neighbor inequalities can fail

A narrower approach compares the good right/left swap probabilities at z for fixed earlier x rank, rather than coupling all suffix labels. Let x rank r fixed, y=t versus t+1, z−y=l or l+1. If conditional forward good probability is at least as large in the earlier fiber and conditional backward good probability at most as large, swap-count bijections would prove fixed-first-anchor CPC.

The isolated backward comparison fails in this eight-label poset:

    1<2<7,  0<4<7,  3<5,  3<6.

Marks x=1 rank3, y=6 at rank4 or5, z=4. For gap l=1 or2 the counts are

| | l=1 | l=2 |
|---|---:|---:|
| y=4 | 6 | 7 |
| y=5 | 7 | 6 |

At gap2, the good left-swap counts for z are 6 out of 7 in the earlier fiber and 5 out of 6 in the later fiber. The left good probability drops, since 6/7>5/6, reversing the needed inequality. The total conditional CPC determinant remains positive (7·7−6·6=13): the forward comparison compensates. Thus one needs a combined ratio inequality, not individual neighbor monotonicity. A random sample of 108,866 positive four-fiber cases found no forward-good violation and this one backward violation. No forward theorem claimed.

## 5. Ordinary endpoint probabilities fail after pinning a rank

A potential Virtanen-style prefix set rate argument would require last-label probabilities to decrease on enlarging a prefix by one maximal label, with earlier marker's absolute rank fixed. This fails already on five versus six labels. Q has sole relation 1<4 on {0,1,2,3,4}, pinned x=1 at rank4. Q has six conditioned extensions, none with last label0 since 4 must be last. Add isolated label5 (a new maximal): the larger poset has 48 conditioned extensions, six with label0 last. The last-label probability grows from 0 to1/8. This rules out assuming the unconditioned endpoint comparison continues to hold after fixing the earlier rank.

## 6. Status and replay

The conditional fixed-first-anchor positive-gap MLR conjecture itself was not contradicted: 273,153 feasible fixed-first-anchor neighboring y-rank pairs sampled, 4,454,367 cumulative comparisons and 7,202,572 exact MLR cross-products passed. But the three stronger proof premises in Sections 3–5 are false. The correct combined-ratio question, and the summation across the rank of x required for unrestricted CPC, both remain open.

The exact finite counts in Sections 2–5 are kernel-checked by FixedAnchorCPCBarriers.lean (no axioms for the count equalities, propext for the ratio inequality; no native_decide). The exploratory tests can be rerun with `node conditional-anchor-frontier-replay.cjs`. The random tests are exploratory and do not establish any unproved conditional coupling. The main new valid deletion theorem is in GeneralWindowIdealDeletion.md; it supports the tail-lifting reduction when the required prefix coupling actually exists.
