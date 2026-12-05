# Three long lines cannot cover 90% of the ground

Let G be an intersection-closed family on n ≥ 64,000,000 labels, containing ∅ but not U, of rank at most five. Rank is the maximum number of strict inclusions on a chain from ∅. Suppose every label occurs in at least half the members of G. Then **the union of any three distinct rank-two closed sets with closed constituent singletons has size less than 9n/10**.

This finishes the three-line density question under these hypotheses, not the height-six Frankl conjecture. In particular it leaves families with more distributed large lines, small n, and other geometries open. In the usual complementary normalization, the assumptions apply when the union-closed family is nonempty, excludes the empty set and has chain length at most six.

## Inputs from the preceding reduction

Use the [three pair planes reduction](frankl-height-six-three-pair-planes.md). Suppose the three marked lines H₁,H₂,H₃ have union U₀ of size u ≥ 9n/10. That reduction gives three distinct closed rank-three pair planes P₁₂,P₁₃,P₂₃, and pᵢⱼ > 89n/100 containers for each. Here g(X) denotes the number of members containing X, and |G| = 2t (t may be a half-integer). Also, with ε = 90t/n, the total line count is Σg(Hᵢ) ≥ 3t−ε and Σpᵢⱼ ≥ t−ε. The intersections of two distinct pair planes are their shared rank-two lines. The [universal plane marginal cap](frankl-height-six-crowded-plane.md) gives g(W) ≤ (2t+5n)/3 for any closed rank-three W, and a closed set of rank at least four has at most n containers under these hypotheses.

Write M for the union of the three pair planes, E = U−M, and e = |E| ≤ n/10. A member containing two planes contains all three, since it contains all three lines. The triple class has size J ≤ e+1: if nonempty its common intersection contains M, has rank at least four, and its strict containers have disjoint excesses supported on E. Write S for the total size of the three disjoint pure classes (each contains exactly one plane), and R for the number with no full marked line.

## Pure trace and near-half residual constraints

A pure container A of Pᵢⱼ has A∩M = Pᵢⱼ. Indeed for either other plane P, A∩P contains their shared line. If it also contains any point of P outside the shared line, it equals P by rank, contradicting purity. Thus if E is empty, each pure class has size at most one, contradicting pᵢⱼ−J > 89n/100−1. Assume E is nonempty.

For each y∈E at most e pure containers of a given plane contain y. If this subfiber is nonempty, its intersection C has rank at least four, since it strictly extends the plane, and contains y. All strict excesses above C are disjoint and lie in E−{y}, by the fixed trace on M. Including C gives at most e. This argument does not assume that exterior singletons are closed.

Consequently g(y) ≤ 3e+J+(2t−S−J) = 2t−S+3e. Counting full marked lines exactly gives Σg(Hᵢ) = 2t−R+S+2J, because a no-plane member has at most one full line. From the two half-frequency lower bounds we obtain
```
R ≤ 2J+3e+ε.
```
But R ≥ u+1 ≥ 9n/10+1, due to the singleton members on U₀ and ∅. It remains to eliminate large t, where the line marginal loss ε could conceal this contradiction.

## A linear upper bound and the contradiction

If t ≥ 12n, the class with none of the three planes has size 2t−Σpᵢⱼ+2J ≤ t+ε+2J. Each exterior y appears in at least t−3e−J such members. The elementary bound for intersections of k subsets of a common finite class shows that any k ≤ 4 distinct exterior labels occur together in at least
```
t−12e−10J−3ε ≥ t−(11/5)n−10−270t/n
```
such members. The right side is greater than both n and (2t+5n)/3 when n ≥ 64,000,000 and t ≥ 12n. In particular the closure of any one to four exterior labels exists and has rank at most three. Start with one exterior label and greedily add an exterior label outside the current closure. Each addition strictly raises rank, so the process stops after at most three generators, with a closed W containing E. Its occurrence exceeds (2t+5n)/3, so the marginal cap forces W to have rank at most two.

The proper nonempty closed subsets of W are pairwise disjoint, since each has rank one. Therefore at most e of their traces on E are distinct and nonempty. Adding the empty trace and the full W trace, there are at most e+2 traces on E among all members. Since each pure class is already fixed on M, it too has size at most e+2. This contradicts pᵢⱼ−J > 89n/100−e−1. Therefore t < 12n.

Now ε < 1080. The earlier inequality gives R < n/2+1082, contradicting R ≥ 9n/10+1. This closes the only case left by the three-pair-planes reduction.

## Verification boundary

The proof is written above and independently reviewed. The Lean companion proves the strict scalar inequalities over ℚ; it does not formalize the family argument. The JavaScript replay tests the pure traces and incidence identities on small constructed intersection-closed families, plus exact numerical margins. Neither a proof of unrestricted Frankl nor a priority claim is made.

Literature cross-check, Nov 29, 2026: [Tian’s height-four and height-five paper](https://arxiv.org/abs/2608.25147), [the earlier height-three treatment](https://arxiv.org/abs/2112.06659), and [the height-five manuscript](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/) address different cases. Direct live Google results were not accessible; indexed searches are not a priority certification.
