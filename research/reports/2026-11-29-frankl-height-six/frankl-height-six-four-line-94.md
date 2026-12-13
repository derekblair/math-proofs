# Four rank-two lines cannot cover 94% of the ground at height six

Let G be an intersection-closed family on n ≥ 64,000,000 labels, containing ∅ but not U, of inclusion rank at most five. Suppose each label occurs in at least half the members of G. The union of any four distinct rank-two closed sets with closed constituent singletons has size strictly below 94n/100. No singleton assumption is made outside the four lines. This is a structural bound, not the full height-six Frankl conjecture.

## Setup and a missing pair

Suppose four such lines H₁,…,H₄ have union U₀ of size u ≥ 0.94n. Set d=n−u≤0.06n and |G|=2t. By the [three-line result](frankl-height-six-three-pair-planes-final.md), each line size kᵢ>0.04n, so both kᵢ−1 and every exclusive side of a pair have size at least n/26. The earlier [uniform trace cap](frankl-height-six-exterior-five-block.md) gives t≤2.5n². The count gᵢ of containers of Hᵢ is at least (1−1/(kᵢ−1))t, by summing the point marginals over the line and using that proper line traces have at most one point. In particular
```
Σᵢgᵢ ≥ 4t−ε,   ε=104t/n ≤260n.
```
For any two distinct marked labels, at least u−1 members contain both: there are u−2 other singleton members and ∅ avoiding them both, and the two half-marginals give the inequality. Also the class R of members containing no full marked line has size at least u+1, by the singleton members and ∅.

Call a pair **missing** if it has no rank-three pair closure. Such a pair A,B has joint count J≤0.92n+2: if its closure exists, it has rank at least four, contains at least k_A+k_B−1 points, and distinct strict containers have disjoint excesses. The class R_AB containing neither line has size at most J+52t/n≤131n. For each exclusive cross pair, the deficit after subtracting the joint class exceeds 0.019n. If A and B intersect, a cross-pair container containing one line contains the other (its trace contains the shared label and the exclusive point). The deficits are charged to disjoint parts of R_AB, impossible for at least (n/26)² pairs. So A,B are disjoint.

Use the [opposite support argument](frankl-height-six-three-pair-planes.md): a label of A is supported if it appears in a B-only member, and vice versa. The product of the support sizes is at most |R_AB| by intersecting witnesses. The product of the nonsupport sizes is at most |R_AB|/(0.019n)<6895 by charging the above deficit to R_AB. Relabel so that B has at most 84 nonsupported labels, whence its support is at least half its size and the reverse support on A has size at most 2|R_AB|/k_B≤6550. For any y∈B, average its cross count over the at least k_A/2 x values with no reverse support. The residual charge in the average is at most 2|R_AB|/k_A≤6550. Therefore more than 0.018n A-only members contain y. These fibers for different y are disjoint. In particular every missing pair forces
```
t > (0.018)(0.04)n²/2 > n²/3000.
```

## No coplanar triple

Write Z for the number of full marked lines in a member, L for the number of members with Z=1, and H for the sum of (Z−2) over members with Z≥3. Then
```
Σᵢgᵢ = 4t−2|R|−L+H,   2|R|+L ≤ H+ε.
```
Every triple closure has rank at least four when it exists, with at most n containers. A member with z≥3 has z−2≤binom(z,3). Hence H≤4n and L≤264n.

Draw the graph of existing pair planes on the four lines. If a line has degree at most one, it is in a missing pair, so t>n²/3000. Its gᵢ is at most L, plus all members with three or more lines (at most 4n), all its missing-pair classes (at most 3n), and the one possible rank-three pair-plane class. By the [universal marginal cap](frankl-height-six-crowded-plane.md), that last class has size at most (2t+5n)/3. But gᵢ≥t−65n, giving t≤1013n, a contradiction. Thus the pair graph has minimum degree two.

It follows that if a member contains at least two full lines, it has no new point of an uncontained line beyond the union of its contained lines. In fact every uncontained line has a pair plane with some contained line; a new point together with that contained line would force the entire pair plane. This applies also when a contained pair itself has a missing plane.

For a fixed exact two-line pattern, any member is generated over the pair closure by at most two points outside U₀: the closure starts at rank at least three, and until the target is reached a new point outside U₀ strictly raises rank. The trace on U₀ is already fixed. Thus each exact pair class has at most B(d)=1+d+binom(d,2) members. Any triple joint class now has at most d+2 members. If its closure contains the fourth line, charge strict containers to distinct exterior points. Otherwise there is at most one strict container adding any new point of the fourth line, since it must add the whole line and strict excesses are disjoint. All other strict excesses are exterior.

Therefore H and the number of members with three or more lines are both at most 4(d+2). Counting R, L, the six exact pair classes and the remaining members gives
```
2t ≤ 6B(d)+8(d+2)+ε.
```
At n≥64 million and d≤0.06n this implies t<n²/100. Thus ε<1.04n, and 2|R|≤4(d+2)+ε<1.28n+8, contradicting |R|≥0.94n+1.

## A coplanar triple

If all four lines lie in a rank-three plane, the crowded-plane result already excludes their union, since each has size above n/48. Otherwise the coplanar triple is unique: two such triples share two lines, forcing their planes to agree. Write P for the plane containing H₁,H₂,H₃, and Qᵢ for any existing pair plane of H₄ and Hᵢ, i=1,2,3. The Qᵢ are distinct; if two agreed, their common plane would contain two lines of P and hence be P. All distinct planes on this list share a rank-two marked line, and a member containing two listed planes contains all four lines. Write p=g(P), qᵢ=g(Qᵢ), omitting missing terms.

We first show t<300n. Any member outside all listed plane classes with Z≥2 contains a missing pair H₄,Hᵢ, contributing at most 3n exceptional members. A pure Qᵢ container has Z=2. A P-container with Z=3 contributes at most two to the excess over one; Z=4 contributes one more, charged to a Qᵢ if any exists, or to a separate rank-at-least-four class of size at most n if none exists. In particular,
```
Σᵢgᵢ ≤ 2t+2p+Σqᵢ+9n,
p+Σqᵢ ≥ (4/3−104/n)t−(32/3)n ≥ t−11n,
```
using p≤(2t+5n)/3. Pairwise overlaps of plane classes have size at most n, so the union of plane classes has size at least t−17n.

Let M be the union of the listed planes and E=U−M, so e=|E|≤d. Each pure plane container has trace on M fixed exactly to its own plane: its intersection with any other plane contains their shared line, and any strict extension of that line within the other plane is the plane itself. If t≥300n and E is empty, each pure class has size at most one, contradicting the union lower bound since at most 6n members contain several listed planes. If E is nonempty, each y∈E is in at least t−4n members outside all the plane classes, as containers of a specified plane and y have rank at least four. The residual class has size at most t+17n, so any one to four exterior points have at least t−67n common residual containers. For t≥300n this exceeds n and (2t+5n)/3. Greedily closing at most three generators produces a closed W of rank at most three covering E, with at least that many containers; the marginal cap forces rank at most two. A rank-at-most-two W has at most e+2 possible traces on E (its proper nonempty subsets are disjoint rank-one atoms). Hence each pure class has at most e+2 members, again contradicting the union lower bound: some pure class has size at least (t−23n)/4. This proves t<300n.

A missing pair would force t>n²/3000, so in this linear regime all three Qᵢ exist. Let S_P count pure P-containers, S_Q count all pure Q-containers, and J count the class containing all four lines (equivalently all four planes). Then J≤e+1, since its intersection, if any, covers M, has rank at least four, and strict excesses are disjoint exterior subsets. Now
```
Σᵢgᵢ=2t−|R|+2S_P+S_Q+3J.
```
If E is empty, S_P+S_Q≤4 and J≤1, so 2t+|R|≤11+ε. Since ε<31200 and |R|≥0.94n+1, impossible.

If E is nonempty, any given y∈E occurs in at most e members of each pure class: take the intersection of that subfiber, of rank at least four and containing y, and charge distinct strict excesses to disjoint subsets of E−{y}. Consequently g(y)≤2t−S_P−S_Q+4e, so S_P+S_Q≤t+4e. The line count gives
```
|R|+S_Q ≤ 8e+3J+ε < 0.66n+3+31200,
```
again contradicting |R|≥0.94n+1. This closes the coplanar branch.

The written proof was independently audited. Lean verifies the decisive rational margins, not the family-level proof. The replay checks 211 dense noncoplanar and 417 coplanar-triple closed families, 2,110 tuple capacities, 1,746 pure subfibers, 662 exterior trace sets, and 50,000 exact scalar margins. The literature pointers and priority caveat in the preceding three-line result apply here as well. This does not prove the unrestricted conjecture or assert priority.
