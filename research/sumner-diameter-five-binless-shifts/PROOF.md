# Diameter five: binless good-pair compatibility and shifted median ranks

These are independent sufficient conditions for actual embeddings, not a proof of the general diameter-five case. All arms remain attached to their originally designated center; there is no exchange of roles between centers. The host always has exactly 2n−2 vertices (larger hosts can be restricted first).

## 1. A binless good-pair criterion for arbitrary four footprints

Fix the original center edge c→d. For now centers are bare, all original leaves are crossing, and both arm directions occur. Thus every entering arm has a positive outgoing bundle and every leaving arm has a positive incoming bundle. Let A,B be the two arm counts, Y,X their corresponding leaf masses, q=A+B, and V=X+Y. Put M=2n−2=2(V+q+1), T=M−2 and D=M−1. Let P_Y=Y+u and P_X=X+v be the aggregate signed star-forest capacities, sorted by nonincreasing bundle size within a sign, namely
[
 P_Y=max_jigl(2y_j+sum_{i<j}(y_i+1)igr)
]
and similarly for P_X. A star on j+1 vertices with uniform sign fits in 2j available seats by degree averaging; the queue therefore fits by successively subtracting exactly each already embedded star's mass. In particular A≤u≤Y, B≤v≤X. Define
[
 R=T-P_X-P_Y,qquad s=min(X+A-u,Y+B-v).
]
A vertex is **good** when its indegree is at least P_Y+1 and its outdegree at least P_X+1. Every good outdegree lies in the integer interval [P_X+1,T−P_Y], of width R−1.

### Why a good pair with small mixed categories gives a full embedding

Use the actual directed arc of the pair to label its tail c and head d. Remove these two vertices. Partition the other T vertices into classes E (common predecessor), F (common successor), U={c→z→d}, W={d→z→c}. Put p=max(0,P_Y−|E|), r=max(0,P_X−|F|). Goodness gives p,r≤min(|U|,|W|) individually, since at most one incident center was discarded. If either deficit vanishes, p+r≤min(|U|,|W|) holds outright. If both are positive,
[
 p+r=|U|+|W|-R.
]
Thus max(|U|,|W|)≤R suffices. Dedicate p seats of each mixed class to the predecessor queue, and r other seats of each mixed class to the successor queue. Dedicate E to entering arms, F to leaving arms. At either center, the eligible dedicated predecessor seats have cardinality at least P_Y, and the eligible dedicated successor seats cardinality at least P_X. Process the full sorted entering queue, taking each original arm root and its leaves together from the predecessor seats of its *specified* center. Each next queue item sees enough of its own neighborhood after deleting all already occupied predecessor seats. Process the full leaving queue in its disjoint dedicated region. Every original arc then holds and every image is distinct. This works for every distribution of the arm labels across c,d.

### Binless exact averaging

In a set of k≥2 good vertices put (C_k=inom{k}{2}), (H_j=lfloor j^2/4
floor). For each pair use the actual edge c→d to name its mixed sizes U,W. A fixed external vertex contributes to |U|+|W| exactly on pairs for which it distinguishes the two outgoing adjacency bits. It contributes at most H_k; a fixed vertex inside the set contributes at most H_{k−1}, as pairs containing it do not count. Hence
[
 sum_{
m pairs} (|U|+|W|) le (M-k)H_k+kH_{k-1}.
]
For an edge with tail c, head d, writing o(x) for host outdegree gives
[
 |U|-|W|=o(c)-o(d)-1 .
]
The ordinary sum of absolute pairwise outdegree gaps is at most (H_k(R-1)): sort the scores, decompose into consecutive gaps w_i, and note that the gap across the i-th cut is counted exactly i(k−i) times; the sum of the consecutive gaps is at most R−1. By triangle inequality the total of (ig||U|-|W|ig|) is at most (H_k(R-1)+C_k). Therefore, if
[
 (M-k)H_k+kH_{k-1}+H_k(R-1)<C_k(2R+1), 	ag{B}
]
some pair has max(|U|,|W|)≤R. Indeed otherwise twice the sum of the maxima would be at least (2C_k(R+1)), contradicting these two bounds. There is no restriction on score width beyond being good, no binning, and the integer strict inequality is intentional.

For k=5 the mixed-total bound is 6T+2, while the gap bound including the fixed center-edge offsets is 6(R−1)+10. Thus the sum of maxima is at most 3T+3R+3. In this case (B) is precisely (3Tle 7R+6).

### A sharper three-good-vertex test

Assume R≥3 and take any three good vertices. Write w for the width of their outdegree scores. In a transitive triple the three internal vertices contribute exactly one mixed distinction, and the total adjusted score gaps are at most 2w+3. The external contribution is at most 2(M−3)=2T−2, so twice the sum of the maxima is at most 2T+2w+2. In a cyclic triple the internal vertices contribute exactly three distinctions. If w>0, at least one arc goes from a strictly higher to a lower score, improving the corresponding absolute-gap-plus-one bound by exactly 2; hence the adjusted gap total is at most 2w+1. Adding the external contribution again gives at most 2T+2w+2. If w=0, the estimate is instead at most 2T+4, which is at most 2T+2R since R≥3. Thus the sum of the three maxima is at most T+R in all cases, using w≤R−1. If R≥T/2−1 then T+R≤3R+2<3(R+1), so one of the three pairs is compatible.

### Closing the few-good branch

Let g denote the actual number of good vertices. All nongood vertices split into H (indegree≤P_Y) and L (outdegree≤P_X); these classes are disjoint because P_X+P_Y<D. Induced degree averaging gives h≤2P_Y+1 and l≤2P_X+1. Using h+l=M−g gives
[
 hge2Y+2q+1-2v-g,quad lge2X+2q+1-2u-g.
]
If s≥1 and g≤2s−1, these imply h≥2A+2,l≥2B+2. The relevant semidegree of every H source and L sink is at least n−1: D−P_Y=n−1+X+q−u≥n−1, and dually. At least one of h≥P_X+A or l≥P_Y+B holds. Otherwise their sum is at most P_X+P_Y+q−2≤M−2s−4 while h+l≥M−2s+1.

If h≥P_X+A, embed the two-center skeleton together with all B leaving arm roots in L. This has diameter at most three and order B+2, so the established radius-two theorem fits it into 2B+2 host vertices. Every chosen center has at least h−P_X≥A predecessors in H. Put the entering arm roots into their respective centers' predecessors, greedily, avoiding the fewer than A arms already placed. The case l≥P_Y+B reverses the same construction. Finally every arm root has at least n−1−(q+1)=V eligible seats outside all core images. Greedy leaf placement therefore uses the actual original labeled jobs and finishes.

Thus, whenever some k with 2≤k≤min(M,2s) satisfies (B), **all** hosts work. Two simple corollaries are:
* (sge3) and (7(u+v)le V+8q+6) suffice (k=5).
* (sge2) and (u+vle q+1) suffice (three-vertex test; here R≥2q≥4).

This proves arbitrary nonuniform sizes and arbitrary center footprints in these score ranges. It is not a restricted symmetric family.

## 2. Three shifted maximum-forward windows with exact scheduling

Now allow arbitrary signed leaves at both centers and at every arm, and put I,O for the global incoming/outgoing leaf totals. Keep A,B for the numbers of arms entering/leaving their own centers. For shift (deltain{-1,0,1}), take a maximum-forward order, with left/right exterior wings 2I,2O and a middle of 2(A+B)+2 positions. Put the consecutive centers c,d at middle indices (p=2A+delta,p+1); the edge goes forward in a maximum-forward order. Require (2A+deltage0), (2B-deltage0). Left-arm roles are strong if they enter c, weak if they enter d. Right-arm roles are strong if they leave d, weak if they leave c.

Choose any chronological rank order of the A left roles and B right roles, independently. Require that the shortened block (left if δ=−1, right if δ=1) has a strong last-ranked role. Rank t is one-based. A strong role can always use the nearest 2t−1 positions of its own middle side and still has at least t eligible candidates by endpoint feedback. A weak role can use 2t positions: feedback on this block plus both centers gives at least t+1, of which at most one is its other center. The shortened-block condition ensures that the required window exists even at its final rank. Greedy excludes the at most t−1 previously chosen arm images on its side. Core labels, including their incidences with the two centers, are therefore fixed to distinct genuine host vertices.

Use disjoint regions: left exterior plus left middle excluding all left arm images, and right exterior plus right middle excluding all right arm images. All aligned arm bundles have the full total for their sign available. To see this for the left, let u be an arm's outward offset (zero nearest the centers), so its absolute middle index is (ell=2A+delta-1-u). Every chronological rank (tlelfloor u/2
floor) has outward deadline at most (2t-1<u), hence is physically nearer than this arm. Its earlier occupied left arms are therefore at most (A-1-lfloor u/2
floor). Full-prefix endpoint feedback and deletion give at least
[
 I+lceil(2A+delta-1-u)/2
ceil-(A-1-lfloor u/2
floor) ge I.
]
The right proof uses the exact mirrored argument with B, −δ, and full-suffix feedback. Both centers have the full side guarantee except that d's incoming room is only I−1 at δ=−1, and c's outgoing room only O−1 at δ=1. This follows by taking the left or right whole block together with the endpoint in question and subtracting occupied arms and the other center if included.

For a crossing outgoing job at a left arm at middle position (ell), full-suffix feedback minus positions through d and right arms gives at least (O+A-p+lfloorell/2
floor) seats. For an incoming crossing at a right arm at position r, full-prefix feedback similarly gives at least (I+p-A-lfloor r/2
floor). Inserting the deadlines (2t-1) for strong roles and (2t) for weak gives the following worst-case deficits from the corresponding side total. A deficit is what is subtracted from total I or O, not the demand itself.

| shift δ | left crossing strong | left crossing weak | right crossing strong | right crossing weak | exceptional center deficit |
|---|---:|---:|---:|---:|---|
| −1 | t−1 | t | t | t+1 | incoming at d: 1 |
| 0 | t | t | t | t | none |
| +1 | t | t+1 | t−1 | t | outgoing at c: 1 |

Assign deficit 0 to all other jobs. For any chosen shift and chronological arm rankings, the following exact deadline test suffices: for each positive-demand deficit d>0 of each sign, the total demand of jobs of the same sign with strictly smaller deficit must be at least d. Indeed order the real jobs by decreasing deficit, then the cumulative demand including the last of each tie block is at most total−d. At each job, all previously used same-sign seats are at most that cumulative demand minus its own demand, so arbitrary distinct selections from its actual region pool succeed. Other-sign selections never collide. This is an if-and-only-if test for greedy-order certification using these lower bounds (not an if-and-only-if characterization of actual embeddability).

### A missing-aligned-sign corollary

For example suppose no incoming leaf is aligned, I>0, and use shift +1. It suffices that:
1. there is a strong right crossing arm with at least two incoming leaves; there is also a distinct strong last-ranked candidate, which has zero incoming leaves if any right arm has zero incoming leaves;
2. the outgoing aligned leaf mass is at least 1, and at least 2 if a weak left crossing arm exists;
3. at least one aligned outgoing leaf is not attached to c.

Choose the strong bundle of size at least two first, all other positive right-crossing roles before zero roles, with the specified last-ranked strong candidate last. The size-two bundle and positivity of all subsequent crossing jobs ensure the cumulative preceding incoming mass at chronological rank t≥2 is at least t, paying both strong and weak deficits. If the last role is positive, there are no zero roles by assumption; if it is zero, it adds no job. On the left take positive outgoing crossing jobs first; later in decreasing rank allocation there remain at least t−1 positive crossing leaves and the aligned outgoing mass. This meets both t and t+1 deficits. After crossings place c's outgoing bundle, if any, before other aligned outgoing leaves: item 3 pays its one missing seat. All other aligned outgoing pools have the full global total. Conditions 1–3 allow arbitrarily many roots and arbitrarily large, unsigned or mixed arm bundles at all admissible locations. The exact scheduling test also includes cases outside this simple corollary. Reversal produces the corresponding family missing aligned outgoing leaves.

## 3. Explicit residual and scope

The general diameter-five case remains open. If a bare fully crossed tree is a smallest diameter-five failure, deletion of a whole largest source arm and its leaves leaves a smaller tree of the same diameter bound. At a vertex of maximum outdegree m≥n−1, the remainder fits in its out-neighborhood whenever (mge 2(n-y_{max}-1)-2); the unused room covers the deleted leaves. Thus avoidance forces minimum indegree≥2y_max+2; dually minimum outdegree≥2x_max+2. This argument requires smallest failure; it is not used as an unconditional smaller-tree theorem.

In the bare fully crossed residual, every good edge must have both common-class deficits positive and max(|U|,|W|)≥R+1. If s≥1 the number g of good vertices is at least 2s. For every k satisfying (B), necessarily g<k; the same g<3 applies under the sharper three-vertex criterion. If both aggregate queue thresholds P_Y+1,P_X+1 already follow from the two minimum floors, then g=M, so any k≤M satisfying (B) finishes even without a positive s. The existing dominant-opposite-arm result gives the additional necessary prohibition (V-x-y>2min(x,y)-q+1) for every opposite pair x,y≥2 in a smallest failure. A general way to force a compatible edge under all remaining score and occurrence parameters, or to embed when no such edge exists, is not claimed. For unaligned mixed-leaf cases not fully crossed, the shifted deadline test is sufficient but may fail for every shift and ranking. Neither residual can be dismissed by the conservative capacities alone.

The older diameter-four theorem is used only for the smaller arm-root skeleton in the few-good branch. The diameter-five work here is analytic with supplementary finite controls, not Lean-verified. No priority claim is made.
