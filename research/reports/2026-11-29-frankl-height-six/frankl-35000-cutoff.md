# A 35,000 ground-point cutoff for minimum height-six counterexamples

A smallest empty-set-free strict-majority Frankl counterexample of inclusion height at most six must have **fewer than 35,000 labels**. This improves the [50,000 reduction](frankl-50000-cutoff.md). We do not claim to have searched the remaining range.

The complement G of a normalized minimum counterexample is intersection-closed, has 2t members on n labels, rank at most five, ∅ present, full ground absent, 2n−1≤t, and at least t appearances of each label. All normalizations, singleton conditions and point-closure transfer apply as in the earlier proof. Assume n≥35,000.

## 1. High mass t>21.9n

For rank-three planes the earlier .69t occupancy cap is valid here: t≥766,500 and (2+2√(2t))/t<.0033, enough for the [scalar deduction](frankl-990k-cutoff.md). Call a rank-two line long at size 71, ensuring g(H)≥(69/70)t by summing its label marginals.

Apply the same three-line pair-plane decomposition and independent intersection-recovery lemma as in [the 50,000 proof](frankl-50000-cutoff.md). A noncoplanar triple has occurrence union A≥(67/70)t−2n. Trim pure classes below .02t. If all three remain there is no loss; their union gives common residual count at least (3·67/70−2)t−18n>n. With at most two retained, the union loses at most .04t, and the corresponding lower bound (3(67/70−.04)−2)t−14n still exceeds n. At least one pure class was retained (otherwise A<.06t+n). As before, their geometric exterior has a closure W with >n containers.

With three retained, their pure sum is >.820t, so the largest and next largest have >.273t and >.065t, and the smallest at least .02t. This gives g(W)<23,000 by intersection injection. With at most two, the pure sum exceeds .780t, so a single class is impossible by the .69 cap and two have largest >.390t and second >.090t. The product bound gives g(W)<114. This rules out noncoplanar triples.

Five long lines in a common plane violate their marginal sum, since 5·69/70>2+4·.69. Starting with trace 70, the preceding propagation multipliers 131/31, 189/92 and 2.001 bound their exterior below 2,435. After discarding lines smaller than .008n, the q retained lines leave d<2435+(4−q)·.008n. The one-line, two-line, and three-or-four-line union thresholds .88n, .913n, and .921n follow as before. The prior geometric case proofs use the following strengthened boundary estimates.

- One line: its size is at least .88n, hence the original close-line projection and high-block/low-point argument applies with ample size and t margin.
- Two noncoplanar lines: their larger line is at least .4565n. The uniform trace estimate gives t≤4.01((.5435n)^2/2+n+1)<.60n². The neither-line class is then <38n from the reciprocal deficits (each k_i−1>.032n) and joint cap d+1. If the lines meet, disjoint cross-pair demand from this class exceeds capacity. Otherwise the unsupported-side product is at most 76 and the supported-side product at most 38n, giving at least half-supported on one side and reverse support below .145 of the other. The inherited partial frequency inequality gives f(y)>.826n−2−76/.033>.75n, with t>405n from disjoint rank-three fibers. The 16-plane argument again supplies a low f(y)≤.435n+6, impossible.
- Two coplanar lines: trace margin still gives M<.119n and all pure exterior block frequencies above .7n; the cubic gives each pure class above 10n because .7⁴·35,000/8>10³. Thus Δ>9n versus ≤8M+21s<3n if the two top exterior blocks fail to cover. The top frequencies exceed n and contradict the cover-product injection.
- Three or four coplanar lines: exclusives exceed .00791n after losing up to three labels. With s<.079n the neither-line count is <.00315n², so M<.399n. Each pure block frequency is >.443n>2s, enough for its top-block product to contradict r if any two chosen top blocks cover. The crowded-plane inequality has left side >3n or >6n while the right is <1.64n or <2.15n, respectively.

Thus t≤21.9n.

## 2. Projected quartics and heavy-line removal

Suppose a rank-two H has length k>4.79√n. The point-closure transfer gives at least s=n−22.93n/k>.9743n occurrences with every exterior label. Indeed 1+21.9(1+1/(k−1))<22.93. Since 4.79²>22.93, s>n−k, so all the associated closures have rank three and partition the exterior into b≤n−k blocks. The family D of H-containers projected to these blocks has rank at most three, h members, every singleton block, and per-block frequency at least s. Here b²≥2s so b>261. The q=7 star bound gives h≤7t/6+7b/2<29.05n.

For any relative rank-two line L of size ℓ, its star count g_L has g_L≤b−ℓ+1. Marginal trace sums give ℓ(s−b)+(ℓ−1)²≤h−b and g_L≥s−(h−s)/(ℓ−1). In particular ℓ<5.4√n, and two distinct line stars have at most one common member. Call a relative line heavy if ℓ≥400 and long if ℓ≥65 (different thresholds from the ambient lines in Section 1). Heavy lines have g_L>.9039n, giving at most 32 of them by Bonferroni on any 33. Long lines have g_L>.5356n, giving at most 54, with total sum of long star counts at most h+.041n. These last bounds also hold for their stars restricted to any subfamily, with h replaced by its size.

For quartic incidences, normalize the number of pairs (member, four-block subset of that member) by b⁴/24. Every noncollinear quadruple lies in at most one rank-three member, giving normalized contribution at most one. Short (ℓ<65) lines contribute at most 3782/b: use g_L≤b, disjoint block-pair packing, and C(ℓ,4)=(ℓ−2)(ℓ−3)C(ℓ,2)/12. Each collection of long lines with length bound L contributes at most (Σg_L)L⁴/b⁴. On the other hand convexity of (x−3)_+⁴ and the point marginals give normalized fourth count at least (s−3h/b)^4/h³ whenever s−3h/b≥0, since C(j,4)≥(j−3)_+⁴/24.

**Few heavy lines.** If b≥.94n and at most four are heavy, use the 5.4√n length cap for them and g_L≤b. If .90n≤b<.94n and at most six are heavy, use ℓ≤h/(s−b)<847. The remaining long nonheavy lines have length <400 and total star sum ≤h+.041n. Both upper quartic totals are below the Jensen lower bound, by exact boundary comparisons at n=35,000. The lower estimates increase with n, and each upper summand beyond one decreases.

**Many heavy lines.** For b≥.94n and q≥5 heavy lines, or .90n≤b<.94n and q≥7, let b₀ count labels not on any of the q lines; let h' count original members containing none of these lines. Every outside label occurs at most once per heavy star (excesses disjoint), so its residual frequency is at least s−q. Also
```
b₀/n ≥ .94−.02887q, or .90−.0242q, respectively;
h'/n ≤ 29.05−.9039q+C(q,2)/35000.
```
The lower bounds on b₀ use length caps 5.4√n or 847 respectively. The upper bound follows by union inclusion–exclusion, since stars overlap in at most one member.

Count quartic subsets of outside labels inside the original residual members, retaining multiplicities if traces coincide. A noncollinear outside quadruple still belongs to at most one member. A collinear one lies on its original line, which cannot be heavy; short lines give at most 3782b/b₀² in the normalization by b₀⁴/24. The remaining medium lines have total residual stars at most h'+.041n, yielding bound (h'+.041n)400⁴/b₀⁴. Jensen gives lower (s−q−3h'/b₀)^4/h'³. The 54 possible residual ranges (q=5…32 and q=7…32) have positive bracket and strict contradiction at the rational boundary values. Use n≥35,000, b≤n, and the monotonicities already noted. The exact replay and Lean both check these ranges.

**Smaller b.** The same original quartic bounds give a contradiction for .80n≤b<.90n using ℓ<400, and .50n≤b<.80n using ℓ<167 (each from ℓ≤h/(s−b)). For .40n≤b<.50n all lines have length ≤61, so the whole normalized quartic upper is 1+59·58/b. For .30n≤b<.40n use length ≤50 and 1+48·47/b. These also contradict Jensen at n≥35,000. Therefore b<.30n.

## 3. Closing the block and ambient arguments

If .04n≤b<.30n, all relative lines have length ≤43 and the normalized cubic upper is 42 by pair packing. The q=13 bound gives h<(13/12)·21.9n+(13/2)·.30n<25.68n, and cubic Jensen gives >42. Hence b<.04n. Now q=38 yields h<23.26n, and the refined cubic inequality in the [50,000 proof](frankl-50000-cutoff.md) gives
```
h³ ≥ s³(s−b)(1−1/v)(1−2/v),  v=bs/h>10.9.
```
This exceeds (23.26n)³. Every q used here is allowed by b>261. Hence no ambient rank-two line exceeds 4.79√n.

The [third-intersection constraint](frankl-ambient-third-intersection.md) forces a line longer than .02607n at n≥25,000 in the normalized setting. Since 4.79√n<.02607n here, this is impossible. This completes the reduction.

## Verification and scope

[Exact replay](frankl-35000-cutoff-replay.py) verifies 61 scalar inequalities and the full 54-case rational residual table. The [Lean companion](frankl-35000-cutoff-audit.lean) checks both complete residual families and the supporting end margins with standard axioms. A separate independent proof audit checked the geometric arguments and residual trace multiplicity. The full theorem is a written combination of these inputs, not all formalized. The range below 35,000 is unsearched. No priority claim.
