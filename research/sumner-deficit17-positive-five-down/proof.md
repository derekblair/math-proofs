# Deficit-17 positive low-excess: five finite host downshifts

**Scoped theorem.** The 1,519,614 signed target words of the independently certified deficit-17 positive low-excess cohort at stable order n≥33 also embed in every host of size 2n−3 at each n=28,29,30,31,32, after deleting 33−n ordinary inward leaves at their marked hub. They remain 1,519,614 distinct strict qualifying classes modulo oriented isomorphism and global arc reversal at every such order. This proves only this particular positive cohort, not the other positive or zero-excess lanes or the full deficit-17 bridge at any of those orders.

This append-only packet strengthens the previous [n31/n32 transfer and conservative n30 boundary](https://github.com/derekblair/math-proofs/commit/a38110b). It keeps the previously certified host63 witnesses on their exact stable corpus. It is a written proof with finite controls, not a Lean-verified embedding theorem.

## Restating the verified stable interface

Each target has marked hub p and d=16 inbound branches at n33. Let e∈{2,…,7} be inward excess, so there are t=15−e additional outward vertices beyond one reserved outward singleton. No inward branch has order two in this corpus. If q counts the nonsingleton inward branches, 1≤q≤floor(e/2). A particular nonsingleton inward branch has size at most e+1−2(q−1), because every other such branch spends at least two excess units. Every outward component off p has order at most t.

The exact stable replay contains 64 sharded data with 3,300,443 literal comparisons and 1,519,614 signed rooted words: 1,401,649 accepted with width h=3, 116,027 at h=4, 1,937 at h=5, and one at h=6. Every accepted literal pattern has a connected core containing p, inside one common L,h,R split for that signed target in the proof. All leftover components have verified signed feedback deadlines. The pure-outward conservative forward-arm classifier rejected the entire roster; refinement additionally removes more words for t≤12.

## A sharper consequence of rejecting the forward-arm classifier

Let j be in an outward component off p within a connected marked core, at target tree distance s≥1 from p. Suppose an omitted inward remote job B of order b attaches to j, i.e. its root points to j. Then necessarily

    b ≤ min(t−s, t−5).

The first bound holds because the s vertices on the p-to-j arm after p and the b vertices of B are disjoint and all lie in one nonreserve component of size at most t. For the second, follow the maximal initial segment of that target path which is a directed path from p. This selects at least one vertex after p, because the component is outward. If the chosen arm stops before j, the component toward j (which contains B) points inward to the stopping vertex and thus is not a right job. If it reaches j, B itself points inward and is not a right job. Therefore all right jobs together have order at most (t+1)−b−1=t−b, and the reserved outward singleton is one of them. If t−b≤4, there is either no job larger than order two, or just one order-three job and the singleton. The former jobs have zero slack; the latter order-three job needs at most four seats and can precede the singleton. Either choice passes the conservative right queue: running load P at depth i requires 2P+2(U_b−b)−i≤2N_R; the depth credit only helps. Thus the same forward arm would have been accepted by the baseline classifier, contrary to this exact roster. This uses even the old smaller-row cap table, which gives order two cap two and order three cap four.

## Five downshifts for every certificate of width at most five

For a left job of size b and universal cap U, let i be the zero-based central position of its attachment and c count arcs into that attachment from earlier central slots. Its integer offset is o=2(U−b)+2c−i, and it is enough that 2P+o−1≤L for its running prefix P. This is equivalent to its exact feedback deadline. In a median order 0≤2c−i≤i; moving the attachment to the beginning of that central prefix proves the first inequality. The opposite side is unchanged. Use U≤2b−2 for b≥2 and U_1=1, retaining any better original certification.

All exterior p-inward singletons have identical offset o_p≥0. Let there be m of them and order left jobs by nonincreasing offset, putting this group last among ties. Feasibility is unaffected by tie order. If each job before the group has o−o_p≤2(m−k), then one can delete any k≤m of its leaves and shrink L by 2k: its old prefix P is at most P*−m, where P* is the old prefix through the last leaf of the group, so

    2P + o − 1 ≤ 2P* + o_p − 1 − 2k ≤ L − 2k.

Following prefixes shrink by k and still fit. The surviving leaf group itself fits by its final prefix bound. At least m≥16−q−(h−1)≥9>5 exterior leaves exist if h≤5. Target automorphisms on these ordinary leaves make it immaterial which actual leaf identities were removed in the individual literal witnesses; keeping the same central width and right width is valid throughout.

The following integer bounds hold for h=3,4,5 and all k≤5. In each row the indicated upper bound on o−o_p is ≤2(m−k); the complete short finite arithmetic control supplies a direct check of 9,865 individual instances.

- **At p:** b≤e+1−2(q−1), m≥17−q−h, and o−o_p≤2 max(0,b−2). The central contribution cancels.
- **Remote from an inward component:** for distance s≥1, b≤e+1−2(q−1)−s. Let a be the number of central positions neither on the p-to-j path (including p) nor occupied by a p-inleaf. This explicitly includes unused positions. There are exactly h−1−s−a core p-inleaves, so m=17−q−h+s+a. Use o−o_p≤2 max(0,b−2)+h−1.
- **Remote from an outward component:** now b≤min(t−s,t−5) by the preceding obstruction, and m≥17−q−h+s+a as above. Use the same generic upper bound except at s=1,a=0. In that case every central position besides the two occupied by p and j is occupied by a p-inward leaf. If p is not last, its immediate median successor must be j (all other demands incident to p point into p), and all earlier vertices point into p. Thus o_p is p's position and the imbalance at j exceeds it by at most one. If p is last, j is not penultimate because p→j, so j's index is ≤h−3 and its imbalance is no larger than o_p=h−3. The uniform upper bound in this case is therefore 2 max(0,b−2)+1.

No comparison of the old certificates' separate L values or variation across median patterns is needed. The same L−2k split is accepted for every pattern.

## Direct exceptional literal and finite orbit count

The only target accepted at width six is the exact e3 rooted word in stable shard 57 (independently recovered from the final 97 refined t12 input rows). The companion code deletes k=1,…,5 incoming ordinary p leaves, builds each actual signed tree separately, generates the full median window families independently, and verifies placeable splits at true host orders 61,59,57,55,53. Every run uses width six, verifies all 108 exact literal patterns, and closes. No additional search exceptions remain.

For the finite normalization, throughout n≥28 the marked competitive threshold is d=n−17≥11. If another vertex v qualifies at or above this threshold, its total degree is at least d+1≥12. It must lie in an outward component off p of order b≥deg(v)≥12, since every inward original branch has size ≤8. That outward component has order at most t≤13. If v is at distance s from p, then b≥deg(v)+s−1, so s≤2. Consider the maximal directed prefix of its target path from p. If it stops before v, necessarily s=2 and b=13; the entire large component beyond the first step points inward and does not supply any right jobs. All other right jobs are singleton. If the path reaches v, among the b vertices only at most one lies outside the path and v's immediate neighbors (b−deg(v)−s+1≤1). Thus after exposing the path every offshoot inside that component has order at most two; outside it, t−b≤1 additional vertex and the reserve also only yield singleton jobs. All right jobs are zero slack and the original outward classifier would pass. So a different qualifying hub is impossible in this residual.

If p can qualify in reverse, its original outdegree must be at least d≥11. Its outward volume is t+1≤14, so the outward excess (volume minus number of components) is at most three and each job order ≤4. There are at least eight singleton jobs, and all nontrivial jobs have slack at most two. Place nontrivial jobs first and then singletons in exactly the available volume, giving a centered acceptance, again a contradiction. Therefore the marked p and sign are both unique and no higher-cutoff witness exists. Two different signed positive words can neither become equivalent after forgetting the mark nor overlap with the higher deficit-16 family, even at n28. Counts from the 64 stable data thus carry one-to-one. This packet makes no statement about the remainder of the all-class orbit correction or the coverage of nonpositive cases.

## Reproduction

Use the exact previously sealed host63 log, SHA256 `f8a96d696bcc92fdf4238c390001a73f0a95f457898208272462eeccce106fd9`. Run `python3 -B ledger.py ../sumner-deficit17-stable-complete/host63-replay.log` and `node width6.js`; their outputs must match `ledger.log` and `width6.log`. The Python control independently constructs rooted sign counts by multiset convolutions, directly enumerates all central tournaments and orders at h≤6 instead of the Node half-split recurrence, checks every sharded stable row and the full count, and verifies each integer offset case. The JavaScript control is the previously exact acceptance engine applied only to the sole target not covered by the width≤5 proof. Both controls have cold success receipts. No remotes were modified in obtaining this packet.
