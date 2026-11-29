# Third intersections force a large low-rank closed set

Let G be an intersection-closed family on n≥25,000 labels, with 2t members, ∅ present, full ground absent, inclusion rank at most five, t≥2n−1, and each label present in at least t members. Then **some member of rank at most three has more than 0.113n labels**. In the normalized setting this gives a rank-two line with more than 0.02607n points by the established plane occupancy lemma below. This is a structural constraint, not a smaller finite-counterexample cutoff.

Assume contrariwise that every set of rank at most three has size at most .113n. For a rank-four set R, distinct strict supersets of R are maximal and intersect in exactly R. Their strict excesses are disjoint. Thus g(R), its number of containers including itself, is at most n−|R|+1. If |R|≥.29n then g(R)/t≤(.71n+1)/(2n−1)<.356. Summing the t point marginals over R, and using .113n as a bound on every proper trace, gives
```
|R| ≤ .113n (2−g(R)/t)/(1−g(R)/t) < .113n · 2.553 < .29n,
```
a contradiction. All rank-four members therefore have size <.29n.

Choose three distinct members uniformly without replacement. The expected size E of their intersection satisfies
```
E/n ≥ C(t,3)/C(2t,3) = (t−2)/(4(2t−1)) > .12499.
```
A triple intersection cannot have rank five, as a rank-five member is maximal. A triple intersection larger than .113n must therefore equal a rank-four member R larger than .113n. Call the set of its g(R) containers its star. Any pair of distinct members can fall together in at most one such star: their intersection, if they both contain R, must be exactly R, since a proper rank-five common superset would make them identical. In particular all pair mass summed over these stars is at most one, and two stars have at most one common member.

Write N=2t≥99,998. Every star in question has g(R)/N<.222, since g(R)≤.887n+1. Separate the stars at g(R)≥.01N. There are at most 105 on the large side: the union of any 106 would have size at least 1.06N−C(106,2)>N by Bonferroni. Their total star size is at most N+C(105,2)=N+5,460, again using pairwise overlaps of at most one. Thus their total triple probability is at most
```
Σ_R (g(R)/N)^3 ≤ .222²(1+5460/N).
```
The inequality C(g,3)/C(N,3)≤(g/N)^3 holds termwise. For a small star, triple probability is its pair probability times (g−2)/(N−2)≤.01 when g≥3, and zero otherwise. Hence all stars together contribute probability <.062 to the large-intersection event. Consequently
```
E/n ≤ .113+(.29−.113)·.062 = .123974,
```
contradiction.

## Consequence for rank-two lines

In the same setting, the [rank-three plane occupancy proof](frankl-990k-cutoff.md) gives g(P)<.70t. Its earlier scalar proof only needs ε/t<.0128 here for ε=2+2√(2t), since t≥49,999; indeed .70+(2/3)·.70² > 1+1.5·.0128+1/49,999 and 1.5·.70>1+.0128, so both cap branches apply.

If K≤.02607n bounded every rank-two size, then a rank-three P of size >.113n would have
```
g(P)/t ≥ 1−K/(|P|−K) > 1−.02607/(.113−.02607) > .70
```
by the same trace marginal inequality, impossible. If the set obtained in the third-intersection theorem is only rank two, its size already exceeds .02607n. Rank-one sets in the normalized minimum family are singletons. In the general hypotheses above a rank-one member of size >.113n can be substituted as the relevant large lower-rank set; the rank-two existence conclusion is stated for normalized minimum families with singleton atoms.

The [Lean companion](frankl-ambient-third-intersection-audit.lean) checks the exact numerical deductions from the rank and star inequalities. The rank geometry and probabilistic double counts are written proofs. No new numerical finite cutoff or priority claim.
