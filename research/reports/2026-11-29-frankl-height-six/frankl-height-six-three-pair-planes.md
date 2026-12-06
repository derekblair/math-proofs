# Three rank-two lines covering 90% force three distinct pair planes

Let G be an intersection-closed family on n≥64,000,000 labels with ∅ present, U absent, rank at most five, and every label occurring in at least half the members. Let H₁,H₂,H₃ be distinct rank-two closed sets whose constituent singletons are all closed. If their union U₀ has at least 9n/10 labels, the three pair closures exist, have rank three, and are distinct. The three lines must then be pairwise disjoint or all meet at one point. Their pair planes cannot cover every label twice. The remaining three-plane case is not excluded; this is a structural reduction, not a proof of height-six Frankl.

Write u=|U₀| and |G|=2t. By the [two-line exclusion](frankl-height-six-two-line-close.md), deleting any line leaves a union below 173n/200, so each line has size >7n/200. For any two distinct labels in U₀, the other u−2 closed singleton members and ∅ avoid them both, so at least u−1 members contain both by half frequency. The [one-line trace cap](frankl-height-six-exterior-five-block.md) gives t≤(5/2)n² for these line sizes. Proper line traces have size at most one. The [crowded-plane theorem](frankl-height-six-crowded-plane.md) excludes all three lines in one rank-three plane. In particular two of their pair planes cannot coincide.

We will use the [universal rank-three marginal cap](frankl-height-six-crowded-plane.md): for a rank-three closed set P with s=n−|P|, its occurrence p satisfies p≤(2t+n+4s)/3. This does not require any lines in P. If the inequality failed, at most four exterior labels at a time would have more than n common non-P containers. Their closures have rank at most three, so greedy generation yields a rank-at-most-three Q covering that exterior, with more than n containers. The cover-product injection would give p·g(Q)≤2t, impossible as p>2t/3. This argument uses the fact that a P-container with a specified exterior label has rank-at-least-four closure and at most s containers.

## 1. A missing pair plane forces quadratic family size

Suppose at most two pairs have rank-three closures. Select a pair without a rank-three closure and with joint container count J≤7n/10+2, as follows.

If a missing pair involves a largest line, that line has size at least 3n/10, so a joint closure of rank at least four leaves room for at most 7n/10+1 containers. This covers all cases except when exactly two pair planes both involve the largest line H. In that remaining case let C be the missing-pair closure of the other two lines. If it does not exist or has rank five, J≤1. If it has rank four and contains H, it covers U₀, so J≤n/10+1. If C has rank four and misses H, its strict containers' excesses over C are pairwise disjoint. Any strict container adding a label from H−C contains one of the other full lines plus a new H label. Its trace on the corresponding rank-three pair plane must therefore contain that entire plane, in particular all of H. At most one strict container has this property. All other strict containers can be charged to different labels outside H, so J≤n−|H|+2≤7n/10+2.

Call the selected lines A,B, and let R be members containing neither. Each of A,B has at least (1−1/(|A|−1))t or (1−1/(|B|−1))t containers. Both denominators are at least n/30. Hence |R|≤J+60t/n≤151n. A cross pair has at least u−1 joint containers; subtract J to leave a deficit of at least n/5−3≥0.19n. If the selected lines meet, any cross pair in a container of one full line also forces the other (its trace contains the intersection point and the cross endpoint). All these positive deficits must then be supplied by R over quadratically many cross pairs, impossible because one R-member serves at most one pair. Thus A,B are disjoint.

For disjoint A,B, let I_A be labels x∈A occurring in a B-only member, and I_B symmetrically. Intersect one witness of each type to get a distinct R-member for each ordered support pair. Thus |I_A||I_B|≤|R|. A cross pair with neither support direction needs at least 0.19n residual containers, so the product of the two nonsupport counts is at most 151/0.19<795. Consequently one side is supported except for at most 29 labels; write it as B. It has |I_B|≥|B|/2, implying |I_A|≤2|R|/|B|<8,629. At least half the labels of A have no reverse support.

Fix any y∈B, and average its cross counts over that half of A. They receive no B-only term, at most J joint each, and at most |R| in total from R. Therefore more than 0.19n−8,629>0.18n A-only members contain y. For distinct y these classes are disjoint, so 2t>0.18n·(7n/200), hence t>n²/400.

## 2. Zero or one pair plane is now impossible

In a uniformly chosen member, let Z count the fully contained lines out of the three. The total line frequency is at least 3t−90t/n. Since binom(Z,2)≥Z−1, the sum of the three pair counts obeys
```
Σ J_ij ≥ t−90t/n ≥ t−225n.
```
Each no-plane pair count is at most n, and a rank-three plane count is at most 2t/3+5n/3 by the universal cap. Hence zero or one pair plane contradicts this lower bound at t>n²/400.

## 3. Exactly two pair planes are impossible

Write P,Q for the two planes and p,q for their occurrence counts. The remaining pair count is at most n, so p+q≥t−226n and each count is at least t/3−228n≥t/4. Their joint count is at most n. If P∪Q=U, the cover-product injection p q≤2t already contradicts these bounds. Otherwise put E=U−(P∪Q), which is nonempty.

The family outside both plane-container classes has size at most t+227n. Each y∈E occurs there at least t−2n times, since its containers above either plane number at most n. Any at most four exterior labels then have at least t−689n common residual containers. This exceeds n, so greedy generation produces a rank-at-most-three closed W covering E with w=g(W)≥t−689n. The rank-three universal cap excludes rank three for W at this frequency. Thus W has rank at most two.

A container of P together with W, or of Q together with W, has a rank-at-least-four closure because W includes an exterior label. Each of those two joint classes has size at most n. Consequently the family S of members containing none of P,Q,W has size at most
```
2t−p−q−w+3n ≤ 918n.
```
Also at least p−2n≥t/5 members contain P but neither Q nor W, and similarly at least t/5 for Q. Intersect a member X of the first class with a member Y of the second. The output Z lies in S. From Z recover their traces on P∪Q as P∪(Z∩Q) and Q∪(Z∩P), respectively. The remaining variation is on E⊆W. Each X,Y misses full W, so its closed trace there has at most |W|+1 possibilities: the empty set and at most |W| pairwise disjoint rank-one atoms (nonsingleton outside atoms are allowed). W has an exterior label, so it is distinct from all three lines and meets each in at most one label. Thus |W|≤n/10+3, and at most (n/10+4)²≤n²/80 preimages are possible for each Z. Therefore
```
|S| ≥ (t/5)²/(n²/80) ≥ n²/50,000 > 918n,
```
a contradiction.

## A necessary shape in the surviving branch

All three pair planes are distinct. Any point shared by two lines belongs to the intersection of their respective pair planes with the third line. That intersection is precisely the third line (a proper closed subset of either rank-three plane containing it). Thus the three lines are either pairwise disjoint or concurrent at a common point.

For any pair of lines, a container that includes one of the full lines and a cross endpoint includes their full pair plane, by its closed trace on the plane. Averaging its cross-pair counts yields p_ij≥0.9n−1−5n²/(n/30)²>0.89n. Here each residual member serves at most one cross and there are at most 2t≤5n² residual members.

Write b for the number of labels in at most one pair plane. Intersect a triple of containers, one per pair plane. On each of the n−b other labels, at most one of the three original membership bits is not already fixed to one by its own plane, so the intersection determines all three bits. On each of the b remaining labels, the intersection has at most seven inverse membership patterns. The intersection belongs to G. Thus
```
(0.89n)^3 < p₁₂p₁₃p₂₃ ≤ 7^b · 2t ≤ 7^b · 5n²,
```
so b≥log_7(n/8). In particular a double cover by the three planes is impossible.

The paper proof and finite estimates were independently audited. Lean verifies the decisive margins and the finite double-cover reconstruction identity, not the whole family theorem. The replay checks 50,000 exact parameter cases, all 5,460 labeled double covers on at most six points, and 137,256 corresponding reconstructions. No priority claim.

**Follow-up:** [the remaining case is excluded](frankl-height-six-three-pair-planes-final.md), so in this setting the original three-line union cannot reach 90%.
