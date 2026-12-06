# Exact contiguous within-part corridor bounds

A minimum-order robust six-mark noflow, if one exists, cannot have more than **five consecutive forks whose off-arms use only a fixed pair of marks**, or more than **nine consecutive forks whose off-arms use only a fixed triple**. The carried tree may support all six; the restrictions apply solely to the off-arms of the chosen uninterrupted interval. This does not bound an arbitrary interleaving of disjoint mark parts. The full six-mark statement remains unresolved here.

## Exact action on the full profile

At a normalized carried stem write actual mark loads as A·v+B·p over the Klein group, with A=(0,1), B=(1,0), C=A+B. The normalized load sum is A. Fix a reference mark i in the fixed part S and recenter each profile by the load A at i. Every off-arm supported in S now has a vector q in the even-sum vector space on S, with one copy of the Klein group for each of |S|−1 independent coordinates. Outside S its recentered load is zero. The carried profile may have additional supported marks and is not otherwise restricted.

At a selected fork, the exact normalized output is the union of both independent child orientations. On the recentered carried load f their maps are

    f ↦ L(f)+R(q),     f ↦ R(f)+L(q),

over every actual off-arm load q, with the colour permutations L=(A B), R=(A C B), and tau=(B C). The reference A offsets cancel because in the uncentered model the two recoded incoming stems have loads B,C, which sum to outgoing A. We compose both possible maps at every fork. Thus the exact recentered profile after the entire interval is the union of g(F) over the computed affine maps g, with F the actual starting profile. Start with {identity,tau}, which leaves F exact by root palette symmetry. For a fixed part of s marks, these maps form a group of order 6·4^(s−1), recorded faithfully on the translations supported in the part and one common colour permutation. In particular the transform action remains exact on all six original mark projections.

If a resulting transform family is closed under left translations by A and B at one marker pair, then applying this family to **every** load in the starting F proves that the resulting exact profile has this pure pair period. Any such period is impossible by the established five-mark merge argument on the original robust six-mark quotient. This uses the exact family, not an arbitrary lower envelope of off-arm choices.

## Sound pruning and exact caps

All actual profiles of off-arms arise from the leaf/fork grammar. Close this grammar on the chosen pair or triple, excluding pure pair periods at any rooted node, a sound exclusion in the original robust noflow. The fork alphabet therefore has five profiles for a pair and 70 for a triple. A fixed mono off-arm has exactly one possible normalized load; any true nonmono arm admits both B and C at every supported mark by the verified scalar lemma.

If the exact transform family stays unchanged at a nonmono step, the exact carried profile stays unchanged. The previous exact corridor width lemma forbids this; a same-size nonmono fork induces pure pair translations from its tau-paired off-arm alternatives. Therefore these steps can be discarded independently of cuts.

Finally three consecutive mono off-arms on one mark can be replaced by two. Recenter at that mark: the two maps then have no translation and are L,R. Starting from a tau-invariant profile, two consecutive copies already yield the full orbit under all six colour permutations (the two-step products composed with either identity or tau give all six). Further repeats have exactly the same profile and actual support. Every original paired clipped cut also stabilizes after two copies by the prior exact cap lemma. In detail, for every one of the 31 marker masks a mono off-arm has cost pair (0,1) or (1,0) depending solely on its mark side; its actual tree shape is irrelevant. The same mono cost update is idempotent after two iterations for every incoming pair with absolute difference at most one and all costs clipped at four. Thus the removal preserves every paired cap jointly and cannot occur in a minimum-order noflow. This is the only shortening in the finite search; period pruning separately gives an actual contradiction to noflow. No dominance is assumed for an arbitrary root or a partial list of caps.

## Complete finite controls

Track the exact affine set, the last mono letter if any, and its run length (at most two). At each step try every literal off-arm profile. Discard only the cases just proved. For a pair the exact live layer counts, from length zero through six, are

    1, 5, 17, 19, 10, 4, 0.

For a triple the counts through ten are

    1, 70, 550, 1279, 1434, 1203, 697, 349, 126, 45, 0.

This bounds every permitted physical interval by the last nonempty layer. These are maximal lengths in the relaxed transfer automaton, not claims that excluded noflows exist or that actual noflow bounds are sharp. Two independent programs rebuild the root profile alphabets and affine data using different orientation/translation implementations. Ordinary Lean 4.27 certifies the smaller exact layer exhaustion. The exact graph and cap bridge is described above and in the preceding pumping packet; the triple code is exact executable verification, not a Lean-kernel computation.

## Replay

Run `./replay.sh` with Python 3, a C++20 compiler supporting `__uint128_t`, and Lean 4.27. No external inputs, network, or solvers are needed.
