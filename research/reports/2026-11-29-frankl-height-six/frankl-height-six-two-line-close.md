# Two rank-two lines cannot cover 86.5% at height six

Let G be an intersection-closed family on n≥64,000,000 points, with ∅ present, U absent, inclusion rank at most five, and every coordinate in at least half the members. Suppose H₁,H₂ are distinct rank-two closed sets whose constituent singletons are all closed. Then
```
|H₁ ∪ H₂| < 173n/200.
```
This applies to any two long lines in the complement of a smallest height-six counterexample to the empty-set-free strict-majority Frankl statement, by the [local singleton reduction](frankl-height-six-twelve-percent-exterior.md). There is no separation assumption outside the two lines. The unrestricted height-six conjecture is not settled.

Write u=|H₁∪H₂|, d=n−u, |G|=2t, k_i=|H_i|, and suppose u≥173n/200, so d≤27n/200. The larger line has size at least u/2 and, by the [5n/32 exterior bound](frankl-height-six-exterior-five-block.md), size less than 27n/32. Consequently both lines have more than n/48 points, and each exclusive side H_i−H_{3−i} has at least n/49 points. They meet in at most one point. Let J count members containing both lines, and R be the members containing neither. A proper trace on either line has at most one point. For any exclusive cross pair, the other u−2 singleton members of the union and ∅ avoid both, so at least u−1 members contain both: half marginals make their joint count at least the count avoiding both. Each R-member serves at most one exclusive cross pair.

## 1. No common rank-three plane

In this case J≤d+1 because a joint closure, if it exists, has rank at least four. The one-line uniform cap t≤(401/100)(B(n−k_i−1)+n) gives t≤(5/2)n², with B(m)=1+m+binom(m,2). This uses k_i≥16, n−k_i−1≤n−4, and B(n−4)+n≤n²/2. As each line has at least (1−1/(k_i−1))t containers, inclusion–exclusion yields
```
|R| ≤ J + t((k₁−1)^−1+(k₂−1)^−1) ≤ 528n.
```
For this last estimate, set m=min(k₁,k₂)>n/48. The bound J≤n and the sum of reciprocals at most 4/m give |R|≤11n²/m.

If the lines intersect, a cross-pair container containing one line contains both: its trace on the other contains the shared point and the cross endpoint. Thus every exclusive cross pair requires at least u−1−J≥(73/100)n−2≥n/2 members of R. There are at least (n/49)² pairs and the individual demands are disjoint. This is impossible under |R|≤528n.

Now assume the lines are disjoint. Let I₂ be the H₂ labels y supported by a member containing H₁ but not H₂, and define I₁ symmetrically. Opposite witnesses intersect in a member of R with exact traces {x},{y}; hence |I₁||I₂|≤|R|. This [injection is checked in Lean](frankl-height-six-disjoint-near-cover-audit.lean). A pair with neither support direction needs at least n/2 residual containers as above. The product of the nonsupported label counts is therefore at most 1,056, so one side is supported except for at most 33 labels. Relabel so |I₂|≥k₂/2. The reverse support then satisfies |I₁|≤2|R|/k₂≤50,688, leaving at least k₁/2 labels x∈H₁ without reverse support.

Fix y∈H₂ and let f(y) count H₁-only members containing y. Sum the cross-pair lower bound over all those x. There is no H₂-only contribution; the joint class contributes J per pair and R at most |R| in total. Dividing by the x count gives
```
f(y) ≥ (73/100)n−2−2|R|/k₁ ≥ (73/100)n−50,690 > (72/100)n.
```
Thus each closure P_y of H₁+y has rank three: higher rank would give at most d+1 such members because their trace on both lines is fixed to H₁+{y}. The planes for different y are distinct or they would contain H₂. The f(y) classes are disjoint, so t≥Σ_y f(y)/2≫n; in particular t>405n.

Apply the [16-plane and low-point argument](frankl-height-six-disjoint-near-cover.md) above H₁. All rank-three planes through H₁ have disjoint exterior blocks and at most n joint containers. Sixteen P_y give h≤16t/15+8n for h=g(H₁), and at most four plane blocks have frequency ≥2t/9. Every exterior label not in a rank-three block has frequency at most n above H₁, hence is low. Any at most four low labels share at least (1/9−3/(k₁−1))t>n common members outside the H₁-containers. Their closures have rank at most three. Greedy generation gives a closed Q of rank at most three with every low exterior label and |Q∩H₁|≤1. All but four H₂ labels are low, in distinct plane blocks, so Q contains H₂.

For y∈H₂ low, count its H₁-only containers. If no high block is selected, the trace on Q determines the whole member, contains y and no other H₂ point, and is proper in Q. There are at most d+2 such traces: besides the singleton y, rank-two lines through y use distinct additional points outside H₂, in Q−H₂ of size at most d+1. If a specified high block is selected, the member contains both P_y and that high block's distinct rank-three plane. The joint closure has rank at least four, and its H₁-only fiber is fixed to H₁+{y} on the two lines. Hence at most d+1 containers per high block. Counting members with any high block by a union bound gives f(y)≤5d+6≤(135/200)n+6, contradicting f(y)>(72/100)n.

## 2. Both lines lie in a common rank-three plane P

Here P is the joint closure. It may strictly contain the line union. Put E=U−P, s=|E|≤d, and use only exterior labels in E for the next argument. It is nonempty because U is absent. Classes A_i contain H_i but not the other line, and have trace precisely H_i on P, since a proper rank-at-most-two trace cannot strictly contain it. Write p=J=g(P), r=|R|, a_i=|A_i|, Δ=t−r, m'=min(|H₁−H₂|,|H₂−H₁|), and M=r/m'.

Each exclusive side gives p+a_i+r/|H_i−H_{3−i}|≥t. Add and use 2t=p+a₁+a₂+r to obtain (1−98/n)r≤p≤B(s); subtract either line inequality from the total to get a_i≤Δ+M. For n≥64 million, exact margins give
```
r < (913/100000)n²,    M < (9/20)n .
```
Indeed B(s)≤(729/80000)n²+(27/400)n+1 and m'≥n/49.

For x on the exclusive side of H_i and y∈E, the u−1 other singleton members on the union and ∅ avoid both, so g(xy)≥u. Averaging over x, the other line-only class contributes none, the joint class at most s per pair (its y closure has rank at least four), and R at most M per pair on average. Thus every y has A_i frequency
```
g_{A_i}(y) ≥ u−s−M > (7/25)n ≥ 2s.
```
The closure H_i+y lies in A_i and has rank three. A higher-rank closure would allow at most s containers in that fixed P-trace class. Its exterior blocks partition E; projecting A_i onto blocks gives a rank-at-most-three family with every block singleton and pairwise joint frequencies at most s. The cubic bound yields a_i≥g_min^(4/3)/2>n^(4/3)/12. Consequently Δ≥a_i−M>32n. There are at least three blocks on each side by the singleton upper-fiber bound.

For A₁ let the top two block frequencies be f₁≥f₂, and for A₂ let them be h₁≥h₂. Some exterior label belongs to a third A₁ block; considering it and the two top blocks gives its A₁ frequency at most a₁/3+s by subtracting the three pairwise overlaps. Every exterior coordinate has sum of its A₁ and A₂ frequencies at least Δ−s (the P-class contributes at most s and R at most r). Thus h₁≥2Δ/3−M/3−2s, and by symmetry the same holds for f₁. Since each top pair has frequency sum at most a_i+s, each second-top frequency is at most Δ/3+4M/3+3s. If any label were outside both top blocks, summing its two frequencies would give
```
Δ−s ≤ 2Δ/3 + 8M/3 + 6s,    so Δ ≤ 8M+21s.
```
This is impossible because Δ>32n, M<0.45n, s≤0.135n. The two top blocks B₁,B₂ therefore cover E.

Finally intersect a member of A₁ containing B₁ with a member of A₂ containing B₂. Its P-trace is H₁∩H₂, so it is in R. From the intersection Z, recover the first original member as H₁∪B₁∪(Z∩B₂), and the second by swapping indices. This is injective even if the top blocks overlap; its finite set identity is the same [cover-product injection already Lean-checked](frankl-height-six-square-root-lines-audit.lean). Hence f₁h₁≤r, but both top frequencies exceed n and r<n². This contradiction closes the common-plane case.

## Verification and limits

An interactive Gemini Neon XHigh peer pass proposed the common-plane top-two block argument and cover-product closing step. The complete proof and stronger 173/200 constants were independently audited. The accompanying Lean file verifies decisive constants and the margin comparisons, not the combinatorial geometry. The replay checks 3,279 finite covering pairs, 97,655 reconstruction instances and 50,000 exact parameter tuples. The statement is a structural restriction, not a full proof of Frankl at height six or a priority claim.

**Sharper constants:** the [subsequent corollary](frankl-height-six-exterior-low-plane.md#corollary-two-lines-cannot-cover-858) lowers the two-line upper bound to 85.8% under the same assumptions.
