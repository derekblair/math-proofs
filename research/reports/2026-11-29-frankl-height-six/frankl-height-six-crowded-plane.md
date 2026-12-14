# One plane cannot hold a near-cover of long rank-two lines

Let G be an intersection-closed family on n≥64,000,000 labels, with ∅ present, the whole ground set U absent, inclusion rank at most five, and every label in at least half the members. Fix a rank-three closed set P. Then every collection of distinct rank-two lines inside P, each of size at least n/48 and with all its constituent singleton sets closed, has union of size less than 173n/200.

For one or two lines this follows from the [single-line bound](frankl-height-six-exterior-five-block.md) and [two-line exclusion](frankl-height-six-two-line-close.md), respectively. The new claim is for any number q≥3 of lines in a common plane; the assumption of a common plane is essential to the argument. In particular any three coplanar rank-two lines of size at least three in a minimum height-six Frankl counterexample cannot cover 90% of its ground: if they did, the two-line exclusion applied to each pair would force each of the three sizes above (0.90−0.865)n>n/48. There is no assertion about a noncoplanar triple.

Let u be the union size and assume u≥173n/200. Write E=U−P, s=|E|≤27n/200, and |G|=2t. Distinct rank-two lines meet in at most one point. Each line of size at least n/48 contains at least (n/49)²/2 pairs since k−1≥n/49, and no pair lies in two lines. Hence q≤2401. Each exclusive side (labels of that line and no other selected line) has e_i≥n/48−2400≥n/49 labels.

## Frequency estimates on the exterior

Partition into the P-containers of size p=g(P), the q classes A_i of size a_i with trace H_i on P, and a residual class R of size r containing none of the selected lines. This partitions G because two distinct rank-two lines inside P generate P, and no proper trace on P strictly contains a rank-two line. Let ε=Σ_i 1/e_i≤49q/n<1. Summing half-frequency over the exclusive side of line i gives
```
p + a_i + r/e_i ≥ t.
```
Indeed other A_j miss that exclusive side and any residual member hits it at most once. Add over all q and use p+r+Σ_i a_i=2t:
```
(q−2)t + (1−ε)r ≤ (q−1)p.
```
Since t≥(p+r)/2 this implies (q/2−ε)r≤(q/2)p. The rank-two upper fiber of P on E gives p≤B(s)=1+s+binom(s,2), so
```
r ≤ B(s)/(1−98/n) < (913/100000)n².
```
The finite comparison is the [two-line arithmetic](frankl-height-six-two-line-close-audit.lean). In particular r/e_i < 0.45n uniformly in q.

For a label x exclusive to line i and y∈E, the u−1 other singleton members on the union and ∅ all avoid x,y. Half marginals thus give at least u joint containers. Average in x: the P-containers with y number at most s by the rank-four upper fiber cap, the other A_j contribute zero, and R contributes at most r/e_i on average. Therefore every exterior label y has A_i frequency more than (0.865−0.135−0.45)n=0.28n>2s. In A_i the fixed P-trace is H_i. The closure H_i+y must have rank three, since a higher-rank closure would have at most s containers in that trace class. As in the two-line proof, rank-three closures partition E into blocks for each i; over these block labels the A_i-family is intersection closed of rank at most three, with all singleton blocks and minimum frequency more than 0.28n. Distinct blocks have joint frequency at most s. The [cubic frequency bound](frankl-height-six-block-frequency.md) gives a_i>n^(4/3)/12; thus t>16n.

## A plane-marginal cap

For any y∈E, at least t−s members not containing P contain y. The non-P class has size at least t−s, so the bound for four labels is the weakest. Any set of one to four labels from E is therefore in at least 3p−2t−4s such members (apply the union bound on missing labels, in a family of size 2t−p). If this exceeds n, the closure of every such set has rank at most three. Greedily adding a new exterior label outside the current closure then yields a rank-at-most-three closed Q containing every exterior label, with g(Q)>n. Since P∪Q=U, intersection injects the product of the P and Q occurrence classes into G by [the finite cover-product identity](frankl-height-six-square-root-lines-audit.lean). But p>2t/3, so p g(Q)>2t, impossible. Consequently
```
p ≤ (2t+n+4s)/3,    and hence t−p > (241/50)n.
```
If q≥5, the line sum already gives p≥3t/4, incompatible with this cap because t>16n and s≤0.135n. It remains to handle q=3 and q=4.

## No pair of top blocks covers the exterior

For each i pick a top-frequency block T_i of its exterior partition and write f_i for its frequency in A_i. Each f_i>0.28n. If any T_i,T_j (i≠j) cover E, intersect an A_i container of T_i with an A_j container of T_j. The result is in R: its P-trace is H_i∩H_j of size at most one. Exactly as in the earlier two-line proof, its exterior trace recovers both original containers when joined to the respective top blocks and fixed P-traces. Thus f_i f_j≤r, impossible since f_i f_j>0.0784n² and r<0.00913n².

So for each pair of sides i,j, take an exterior label y outside both their top blocks. Its frequency in A_i is at most a_i−f_i+s, by allowing its overlap with the top block's class to be at most s; similarly for j. In all remaining sides it is at most a_ℓ. The total exterior marginal across the A_i is at least t−r−s, since at most r residual and s joint P-containers can contain y. With Σ a_i=2t−p−r, this proves
```
f_i+f_j ≤ t−p+3s.
```
Sum over pairs to get Σ f_i≤(q/2)(t−p+3s). On the other hand, the maximum frequencies dominate the sum at any exterior label, so Σ f_i≥t−r−s≥(q−1)(t−p)−εr−s by the line sum. Combining gives
```
(q/2−1)(t−p) ≤ εr+(1+3q/2)s.
```
For q=3 the right side is below 2.08461n while the left exceeds 2.41n. For q=4 the right side is below 2.73448n while the left exceeds 4.82n. Both contradictions use only ε≤49q/n and the displayed residual and exterior caps.

## Verification and limits

The paper argument was independently reviewed. Companion Lean verifies the residual, exclusive-side and closing arithmetic; the combinatorial proof uses the earlier separately checked finite cover-product identity. The replay checks rational margins over 50,000 exact parameter tuples, not existence or nonexistence of actual large families by enumeration. This is a structural exclusion, not a resolution of height six or a priority claim.
