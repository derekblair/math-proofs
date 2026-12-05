# A 50,000 ground-point cutoff for minimum height-six counterexamples

Any smallest empty-set-free strict-majority counterexample to Frankl's conjecture of inclusion height at most six has fewer than **50,000 ground labels**. This improves the [80,000 cutoff](frankl-80000-cutoff.md). The finite range below 50,000 is not enumerated.

Use the previously established normalized minimum complement G, with n labels, 2t members, t≥2n−1, inclusion rank at most five, ∅ present, full ground absent and at least t occurrences per label. Write g(X) for the number of its members containing X. The minimum normalization, rank, singleton and witness hypotheses are the same as in the earlier proof.

## High mass: t>21n is impossible

Suppose n≥50,000. Call a rank-two line long when its length is at least 101, so its container count is at least .99t. Each rank-three plane has g(P)<.69t at t>21n: the [existing geometric and scalar deduction](frankl-990k-cutoff.md) works with ε/t<.0028 at t≥1,050,000, since .69+(2/3)·.69² > 1+1.5·.0028+1/1,050,000 and 1.5·.69>1+.0028.

If three long lines were not coplanar, their [pair-class decomposition](frankl-height-six-linear-20.md) gives union A≥.97t−2n. Retain the original pure classes with size at least .02t; at least one survives because the loss of all pure classes would imply A<.06t+n. All multi-plane members stay in the union of retained occurrence classes. With three retained classes, A'=A and any at most four exterior labels share at least .91t−18n>n residual containers. With one or two retained classes, A'≥.93t−2n and the analogous bound is .79t−14n>n. These are the earlier residual formulas 3A'−2t−4s'n with s' retained classes.

As before, greedy generation yields an exterior closure W with g(W)>n. If three survived, the pure classes have total above .827t, since there are at most n multi-plane members. The largest, second, and last class frequencies are at least .275t, .0685t, and .02t, respectively, using the .69 cap for the largest. The earlier intersection-recovery injection bounds g(W)<22,000. If there are at most two, their pure total exceeds .787t, so one is impossible and two give frequencies above .3935t and .097t, hence g(W)<105. This contradicts n≥50,000. Thus all long triples are coplanar, at most four long lines exist, and their exterior has fewer than 3,480 labels using base trace 100 and the same multipliers 131/31, 189/92 and 2.001.

Discard lines of size less than .008n. The resulting exterior is under 3480+(4−q)·.008n for q retained lines. Some line survives; if q=1 its size exceeds .88n, if q=2 the union exceeds .913n, and if q=3 or 4 the union exceeds .921n. The established close-cover proof applies with the following explicit boundary adjustments:

- The .88n one-line proof used only t>19.4n, k≥2000 and the prior geometric cases, all true here.
- For the noncoplanar pair the neither-line class still has size <157n. If the lines meet, disjoint cross-pair demands already exceed its capacity. If they are disjoint, reverse support costs at most 9520 absolute labels and occupies <.418 of the relevant side because k₁k₂>.033·.4565n². The half-free averaging bound is f(y)>.826n−9522>.63n, enough to force t>(.033·.63/2)n²>405n and contradict the inherited low-block estimate f(y)≤.435n+6. In the intersecting case the number of exclusive cross pairs exceeds (.032n)²>314.
- For a coplanar pair, the same M<.119n and pure block frequency >.7n give pure classes >11n as .7⁴·50,000/8>11³. Thus Δ>10n, versus Δ≤8M+21s<3n if the two top blocks fail to cover the remaining labels. Both top frequencies exceed n, so the cover-product injection is again impossible.
- For three or four coplanar lines, every exclusive side exceeds .00793n (it can lose up to three labels). The same r<.00314n² gives M<.396n and pure block frequency >.446n>2s. The top-block product precludes a covering pair. The crowded-plane inequality has left side >3n or >6n and right side <1.63n or <2.15n. Again impossible.

Therefore t≤21n.

## Low mass: budget the total occupancy of long projected lines

Suppose a rank-two line H has length k>4.71√n. With t≤21n the same transferred witness bound gives at least s=n−22.1n/k>.979n occurrences with every exterior point, since 1+21(1+1/(k−1))<22.1. Because k²>22.1n, s>n−k and all these closures have rank three. They partition the exterior into b≤n−k blocks; use the projected rank-three family D with h members and all singleton blocks as before. Thus s>b, b²≥2s and b>312. The q=7 overlap bound gives h≤7t/6+7b/2<28n.

For any rank-two line of length ℓ in D, g_L≤b−ℓ+1 and ℓ(s−b)+(ℓ−1)²≤h−b as in the 80,000 proof. Therefore ℓ<5.3√n. Here call a projected line long at length 35. Such a line has g_L≥s−(h−s)/(ℓ−1)>.184n. Two different projected lines have at most one common container. If there were 160 long projected lines, the union of the first 160 container classes would exceed 160·.184n−12,720>28n. Thus there are at most 159. More importantly, their **total** sum of container counts is at most h+binom(159,2)<28.252n, by the second Bonferroni bound, rather than 159 times the maximum of an individual count.

Let z be the sum of all block-triple incidences divided by b³/6. Noncollinear triples contribute ≤1 to z, and short lines contribute at most 32 by disjoint block-pair packing. The long lines of length at most L add no more than 28.252n L³/b³, using total container count. The previous Jensen argument gives z≥(s−2h/b)^3/h² whenever s−2h/b≥0.

- For b≥.90n, use L<5.3√n. The upper bound is <59 and Jensen gives >59 using s−2h/b>.97775n.
- For .4n≤b<.90n, the line inequality gives L≤h/(s−b)<355, and the upper bound is <41 while Jensen exceeds 41 (indeed >59).
- For .02n≤b<.4n, every line has length <49, so all-line pair packing gives z≤48. The q=10 bound sharpens h<25.34n, and Jensen then gives >48 (indeed >62).

Consequently b<.02n. The q=45 bound gives h≤45t/44+45b/2<22n. Now keep the exact Jensen cubic. Write v=bs/h; here v>13.8 because b>312. For maximal relative line size a, pair packing gives total triple incidences ≤b³(a−1)/6≤b³h/[6(s−b)], using a≤h/(s−b). If there is no line, the total is at most b³/6 and the same latter bound still holds since h≥s>s−b. The function that vanishes on 0≤x≤2 and equals x(x−1)(x−2) for x≥2 is convex (its right derivative at 2 is positive and then increasing). Thus Jensen gives total ≥h·v(v−1)(v−2)/6, since v>2. After cancellation,
$
 h^3 ge s^3(s-b)(1-1/v)(1-2/v).
$
This exceeds (22n)³ at n≥50,000 (in fact it exceeds (32n)³); contradiction. The absolute block count b>312 justifies each q used in this argument.

Finally every ambient line has size at most K=4.71√n<.02107n. At t≥99,999 the .70t plane cap follows from the same geometric argument with ε/t<.009, so no rank-three plane has size at least .096n: such a plane would have g(P)≥[1−K/(.096n−K)]t>.70t. Every rank at most three therefore has size at most .096n. If a rank-four member X had size at least .2498n, use the sharper global bound g(X)≤n−|X|+1 rather than just n. It gives g(X)/t<.3752, and therefore by marginal propagation |X|<2.601·.096n<.2498n, a contradiction. At rank five the propagation multiplier is <2.001. Thus the maximum size <2.001·.2498n<n/2 is incompatible with half-frequency. This concludes the finite reduction.

## Verification and scope

[Lean](frankl-50000-cutoff-audit.lean) checks the normalized cubic comparison in all three block ranges, the sharper closing inequality, and exact numeric propagation and high-mass boundaries, with only the standard axioms. [The exact independent replay](frankl-50000-cutoff-replay.py) checks the boundary inequalities using rational arithmetic. The geometry and minimum normalization remain written arguments, not full Lean formalization; no search below the cutoff or priority claim.
