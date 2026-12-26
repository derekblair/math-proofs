# Deficit 18 at order 32: positive inward cover and exact reversal census

Normalize a marked hub p to have d=14 incoming branches and one actual outgoing singleton reserved. At order 32 there are sixteen spare vertices relative to these singleton attachments. This packet handles every positive incoming excess e>0 in the true host order 61, and counts the full qualifying family. No zero-inward outward fiber is verified here.

## Queue substitution and exact exceptions

Let D=14+e be the incoming forest order. Substitute D incoming singleton leaves, preserving the outward side. The same-order tree meets the previously verified deficit-17 qualification at least fifteen inward branches and the reserved outgoing singleton; use that [predecessor](https://github.com/derekblair/math-proofs/pull/234) to produce D distinct compatible predecessors of one hub. A rootless packing into those seats suffices for the original forest.

Process the nonsingleton sizes b_j in decreasing order, with E_j=Σ_{i≤j}(b_i−1). The seat demand at step j equals E_j+j+s_j, where s_j is the capacity surplus. For b_j≤15 use verified cap2b_j−2. If j=1 then j+b_j−2≤14; if b_j=2 then j+b_j−2=j≤14 by the available slots. When j≥2 and b_j≥3, the inequality (j−2)(b_j−3)≥0 implies j(b_j−1)≥2(j+b_j−3); since j(b_j−1)≤E_j≤16, this gives j+b_j−2≤9. Thus all such demands fit in D. Use ordinary singleton leaves last. If b_j=16, necessarily j=1 and its [verified cap31](https://github.com/derekblair/math-proofs/blob/997dcecbebe357ce7e42a6f2bb39b1f80106cf94/research/sumner-order16-host31-independent/README.md) exceeds D≤30. The possibilities are e=15,[16], or e=16,[16,2]. The only size17 case is e=16,[17], and no larger branch fits the spare budget. The independent audit checks all 911 admissible size partitions and finds these three exceptions only.

## Common host repair

Reserve r marked outgoing singleton successors. For r=1 remove the terminal sink if one exists to use it as reserve; if none exists, keep the whole tournament and reserve any successor of the chosen hub. For r=2 remove all vertices of global outdegree<2, at most three by their average internal outdegree. In this case any working pivot has two original successors to reserve. In both cases choose a pivot p of maximum indegree m of the working tournament T, |T|=Q, and take S=N^-_T(p). Any reserve is outside S, even if kept in T.

In a mode where m is not enough for direct branch capacity, put K=number of working vertices of indegree≤16. Then K(m−16)≤Qm−binom(Q,2), and the latter decreases in Q in all instances below. Trim t distinct original nonroot leaves of a B-b branch (their parents are all retained). Given verified trimmed cap U, use E=m−U seats as exclusions. If K≤E, exclude all lows in S. Alternatively, if K≤2(E+1−t), remove the first E lows in a median order of the low vertices of S or all if fewer. In that ordering a retained low at zero-based index j≥E has at least ceil(j/2) predecessors earlier, of whom at most j−E were not excluded, so has at least E−floor(j/2)≥t protected predecessors. Embed the retained tree in the remaining at least U vertices of S.

Reattach the t leaves greedily, avoiding the hub and reserves. Low inward parents have t protected predecessors that can only have been consumed by at most t−1 previous repairs (or no such parent exists if all lows were excluded). For nonlow inward parents the used predecessor count is ≤(b−t−1)+(t−1)+r=b+r−2≤16 in all modes, because p is not a predecessor of a parent image lying in S. Every such parent has at least 17 working predecessors. Outward parents lose at most b+r−1≤17 available candidates to the same occupied vertices and p, while working outdegree is at least Q−1−m≥19 in the relevant repair ranges. Crucially defer all other target branches and ordinary p-inleaves until after repair. Only the marked root, not every repaired leaf, needs to be within S. The uniform verified smaller capacities used below are B12/22, B13/24, B14/26 and B15/28, all in the [#234 inherited capacity chain](https://github.com/derekblair/math-proofs/pull/234).

## The three exceptional modes

- **e=15,[16].** There are thirteen ordinary p-inleaves and two outgoing singleton leaves; no larger outward job can be made with the one spare besides the already reserved singleton. Using the r=2 rule, Q≥58 and m≥29. At m≥31 use B16/31 directly. For B16 with at most four leaves, the integral [Dross–Havet Theorem 4](https://arxiv.org/pdf/1812.05167#page=8) bound is at most 28 (their proof's auxiliary forest quantity is integer). Otherwise trim two nonroot leaves to B14/26. If m=29 then K≤floor((58·29−1653)/(29−16))=2; if m=30 then K≤floor((58·30−1653)/(30−16))=6. Both meet 2(E+1−2)=2(m−27), respectively 4 and 6. Repair as above; at most 16 seats used in S, leaving at least m−16≥13 ordinary p-inleaf seats.
- **e=16,[16,2].** There are twelve ordinary p-inleaves and one outgoing singleton. Use the r=1 rule, so Q≥60 and m≥30. Use B16/31 if m≥31, otherwise m=30 gives K≤floor(30/(30−16))=2. Trim one nonroot leaf and use B15/28 after excluding those lows (E=2). Repair safely before seating B2. Place the order-2 branch on any two still-unused seats of S, oriented by matching its fixed root to the proper endpoint of their tournament arc (either both seats point to p, as required). At most eighteen seats of S are occupied, leaving m−18≥12 ordinary p-inleaf seats.
- **e=16,[17].** There are thirteen ordinary p-inleaves and one outgoing singleton; Q≥60,m≥30. With ≤4 leaves the integral Dross–Havet bound is 29; with 5 leaves it is 31, so direct applies unless m=30. In that last case trim four nonroot leaves to B13/24; K≤2 and E=6, so exclude all lows. For ≥6 leaves use direct [Ai–Lian Theorem 1](https://arxiv.org/pdf/2608.11667#page=1) cap41 if m≥41, and otherwise trim five nonroot leaves to B12/22. For 30≤m≤40,
  
      K(m−16)≤60m−1770 < (m−16)(2m−52),
      (m−16)(2m−52)−(60m−1770) = 2(m−36)^2+10.
  
  Thus K≤2m−52=2(E+1−5); repair as above. At most seventeen used seats of S leave m−17≥13 ordinary p-inleaf seats.

## Independent signed-orbit census and disjoint ledger

Raw marked product: 125,848,620,453 words. Exactly 138 exceed fourteen inward nonsingleton slots: (e,q)=(15,15) gives 16 (fifteen B2s), (16,15) gives 105 (one B3, fourteen B2s), and (16,16) gives 17 (sixteen B2s). These counts use two rooted signs for B2 and seven rooted types for B3, and the unique possible outgoing forest for spare zero or one. They are disjoint from actual literal correction records.

For conflicting signs at one hub, its degree is at least 28 so its excess relative to the maximal 31 is at most three. The independent script explicitly generates that bounded signed local rooted multiset. For two marked hubs each has degree≥15, so they consume at least 28 degree-minus-one units, leaving two from Σ_internal(deg−1)=30. Enumerate tagged internal skeletons of orders 2,3,4 by connected edge sets, their separate spare-degree allocations and every edge/leaf sign. A third qualified hub is impossible (42>30). Independent literal rerooting and global reversal generate the distinct normalized codes, and test whether another higher-cutoff mark exists. For earlier-cutoff overlaps remove every exact word; for other classes remove repetitions beyond one. The finite predecessor has its own three corrections (one prior overlap and two aliases), so its exact size is 29,261,249,797, not the stable 29,261,249,800.

Results: 40 higher overlaps (26 positive, 14 zero) and 98 excess aliases (48 counted within positive; the rest charged to zero by preserving positive first). Thus

    strict increment = 125,848,620,453−138−40−98 = 125,848,620,177
    total family = 125,848,620,177 + 29,261,249,797 = 155,109,869,974
    strict positive = 125,848,620,453−5,609,297,942−138−26−48 = 120,239,322,299
    strict zero after assigning positive aliases first = 5,609,297,878.

Verified predecessor+positive cover is therefore **149,500,572,096 of 155,109,869,974**, before any new zero-outward evidence. The standard Python replay exits 0 with `D18-N32-POSITIVE-INWARD-AND-SIGNED-ORBIT-PASS`. It prints the full correction signatures, exact small queues and score inequalities. No new Lean claim.
