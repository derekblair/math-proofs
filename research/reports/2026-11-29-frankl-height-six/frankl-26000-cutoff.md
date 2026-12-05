# A 26,000 ground-label cutoff for minimum height-six Frankl counterexamples

**Theorem.** Any smallest empty-set-free strict-majority Frankl counterexample of inclusion height at most six has fewer than **26,000 ground labels**. This improves the [35,000 cutoff](frankl-35000-cutoff.md). It does not enumerate the range left over.

Use the same normalized minimum complement G as in that proof. It is intersection-closed on n ground labels, contains ∅ but not the full ground, has inclusion rank at most five, has |G|=2t with t≥2n−1, and each label is in at least t members. Use the previous minimum-family point-closure normalization and transferred witnesses; do not add an independent assumption that every arbitrary intersection-closed family is normalized. Write g(Q) for the size of the star of Q. Assume n≥26,000.

## 1. A smaller high-mass bridge

We show t≤20.5n using a two-stage long-line argument. The proof uses the same [pair-plane decomposition](frankl-height-six-linear-20.md), [intersection recovery](frankl-height-six-linear-39.md), and [near-cover geometry](frankl-35000-cutoff.md) as before, with the following changes.

Suppose t>20.5n. The earlier plane occupancy bound g(P)<.69t still holds: at t≥512,500 its error (2+2√(2t))/t is below .004. First use long lines of size at least 151. A noncoplanar triple would yield plane occurrence union A≥.98t−2n. Keep each original pure class of size at least .02t. If all three survive, the earlier outside four-label common residual estimate is ≥.94t−18n>n, and the three pure classes have total >.8336t; the product cap is below 21,000. If at most two survive, A'≥.94t−2n and the common residual is ≥.82t−14n>n. The surviving pure mass is >.7936t. One survivor is impossible by the .69 cap; the two-class product bound is smaller. In both branches the greedy exterior closure with more than n containers contradicts the intersection-recovery product bound. Thus there are at most four such long lines in a plane, if there are three or more. The usual trace propagation at base trace 150 bounds their exterior by 5,220. Since n≥25,000, a line H of length at least .1978n exists.

Now redo the noncoplanar triple exclusion on triples containing this H and two lines of length at least 71. The union lower is A≥.9712t−2n. With all three retained, two of the pair planes contain H. A label y outside a pair plane P_i lies with P_i in at most n−|P_i| containers, by the disjoint excess bound for a rank-at-least-four closure. Thus for the four exterior labels the old common-residual bound gains 8|H|:
```
.9136t−18n+8|H| > n.
```
If at most two pure classes retained, A'≥.9312t−2n and .7936t−14n>n. The pure class product bounds are below 23,000. Consequently all size-71-and-up lines lie in one plane when there are at least three (use H and uniqueness of pair-plane joins). There are at most four, and propagation with base trace 70 leaves fewer than 2,435 exterior labels. Their union is at least .9026n.

Here are the final near-cover margins. They refer to the original trace, frequency, and covering arguments, with s the exterior size of the relevant plane in coplanar cases.

- One line: it exceeds .88n, and the prior sixteen-block upper gives at most five high blocks at this t; the six-fiber bound contradicts exterior frequency >.846n.
- Two noncoplanar lines: each exceeds .0226n by the .88 single-line cap, and the larger is at least .4513n. The uniform trace estimate gives t<.605n² and the class containing neither line has <56n members. The disjoint-line unsupported-pair product is ≤112; reverse-support ratio is <.45. The half-free averaging gives partial frequency >.8052n−4958>.60n, so t>169.5n. Six high blocks are impossible from their union ≥4t/3−15n versus h≤16t/15+8n. The final count is therefore at most 6d+7≤.5844n+7<.60n, with d<2435. For intersecting noncoplanar lines the exclusive cross-pair demand already contradicts the neither-line budget.
- Two coplanar lines: r<.00477n², losses M<.212n, and each pure exterior frequency >.593n. The cubic gives pure classes >7.28n; hence Δ=t−r>7n. The two-top noncoverage inequality would instead give Δ≤8M+21s<3.742n. The top-block product excludes the coverage case.
- Three coplanar lines each at least .012n: exclusive sides ≥.01192n give r<.00478n² and M<.402n. Every exterior pure frequency exceeds 2s. The original top-block product rules out a covering pair, and the crowded-plane inequality has left side at least .5(t−p)>3.1775n and right side at most 3M+5.5s<1.742n.
- Three coplanar lines with a smaller one: drop it. The remaining pair union is >.8906n, each >.0106n, and the larger ≥.4453n. With s<.1094n, obtain r<.00604n², losses M_small<.576n and M_large<.014n. Exterior frequencies respectively exceed .205n and .767n. The first exceeds s+1 and gives rank-three blocks, and the second exceeds 2s and yields a pure class of size >10n by the cubic. Thus Δ>10n−.576n>9.42n, using the opposite side's loss. The asymmetric two-top bounds are top_j≥2Δ/3−M_i/3−2s and every non-top on side j at most Δ/3+M_j+M_i/3+3s: at an exterior point off both tops they give Δ≤4(M_1+M_2)+21s<4.66n. In the covering case the two top classes have product larger than r, again contradicting intersection recovery.
- Four coplanar lines: use the stronger aggregate bound 2t+(1−ε)r≤3p≤2.07t, so t≤1.5B(s) and r≤.105B(s)/(1−ε), where B(s)=1+s+C(s,2) and ε≤4/68. Here s<2,435 absolutely and exclusive length ≥68, giving loss <.20n. The usual top-block proof applies, with (t−p)>.31t>6.355n versus right side ≤4M+7s<1.482n.

These contradictions close the high-mass bridge. The appendix replay checks the rational boundaries (using the stronger domain n≥25,000 for this bridge); the geometric reductions are the cited prior ones and the asymmetric/seeded changes above.

## 2. Two ambient line guarantees

If t<15.9n, the [earlier third-intersection proof](frankl-ambient-third-intersection.md) at n≥25,000 gives a line longer than .02607n. For t≥15.9n we sharpen it to **.02946n**.

Write M=2t≥826,800. Suppose every member of rank at most three has size at most .1245n. Every rank-four star has size at most n−|R|+1, hence g(R)/M<δ=.03145. Marginal propagation with proper traces at most .1245n and g(R)/t<.0629 gives |R|<.258n for all such R.

Pairs of distinct G members can belong together to at most one rank-four star; any two distinct stars meet in at most one member. Put τ=.002 and call a star large if its size is at least τM. If there are q large stars and their total incidence D, Cauchy on the M element degrees gives D²/M−D≤q(q−1), while D≥qτM. For q≥717 the quadratic is increasing at that lower bound, so 717 is already impossible by q(τ²M−1)>τM−1. Thus q≤716, and again by the quadratic D/M<1.45. These estimates improve with M.

For three distinct uniformly sampled members, a particular rank-four star of size g contributes probability at most (g/M)^3. The large stars together contribute at most δ²·1.45. Each small star supplies at most τ times its pair probability, so their total is at most τ. Triple intersections cannot have rank five. Therefore their expected size divided by n is at most
```
.1245 + (.258−.1245)(δ²·1.45+.002) < .12499.
```
This contradicts the marginal lower (t−2)/(4(2t−1))>.12499. So there is a rank-at-most-three member of size >.1245n. At t≥413,400 the exact scalar old occupancy argument gives g(P)<.69t: (2+2√(2t))/t<.0045 and both earlier .69 tests still pass. If every line had size ≤.02946n, the same trace marginal inequality on a rank-three member P of that size would force g(P)/t≥1−.02946/(.1245−.02946)>.69. A rank-two witness is already long enough. Hence the claimed .02946 ambient bound.

## 3. Project every such line, then contract the projected budget

Take an ambient line of size k greater than the applicable bound above. The two regimes are displayed below. Write T for an upper bound on t/n, S for a lower bound on the relative residual marginal s/n, and B for an upper bound on the relative number b/n of blocks:
```
     T       k/n lower     S          B
    15.9      .02607      .975       .97393
    20.5      .02946      .97189     .97054
```
The usual [point-closure transfer](frankl-35000-cutoff.md) gives s≥n−[1+T(1+1/(k−1))]n/k. In each case k²/n>1+T(1+1/(k−1)), already at n=26,000, so s>n−k. As before, all the exterior closures have rank three and partition the exterior into b≤n−k blocks. The relative family D has rank at most three, contains all singleton blocks and has per-block frequency at least s. It satisfies b²≥2s. Its h members obey the existing overlap bound h≤q t/(q−1)+q b/2 whenever 2≤q≤b; this uses both the H-star transfer frequency h−t and pair bound b. Its line-star count g_L obeys
```
g_L≤b−ℓ+1,   ℓ(s−b)+(ℓ−1)^2≤h−b,   g_L≥s−(h−s)/(ℓ−1).
```
Distinct line stars meet in at most one member.

**Quartic range b≥.12n.** Cover b/n by rational cells of width 1/1000 with endpoints l,u clipped to B. With h≤Hn for H=7T/6+7u/2, δ=S−u>0, it follows that ℓ≤A=floor((H−l)/δ). Also choose the least positive integer J satisfying Jδ+(J−1)^2/26000≥H−l. Then ℓ/n≤J/26000. To see that this scaled bound remains true for larger n, substitute any candidate length Ln in ℓ(s−b)+(ℓ−1)^2≤h−b and use the monotonicity of n(Lδ+L²)+1/n for n≥26,000,L≥1/26000. The absolute and scaled bounds have different uses: the absolute bound caps the remaining line lengths, while the scaled bound is used to remove line bodies. A smaller *absolute* length at the finite endpoint is not assumed uniform.

Call projected lines heavy at ℓ≥400 and long at ℓ≥40. The star lower bound and Bonferroni show at most 30 heavy and at most 116 long lines; both follow from the global H upper evaluated at u=B. Remove the q heavy stars, including the case q=0. The number b_0 of labels outside all removed lines is at least (l−qJ/26000)n. The upper normalized remaining family size is
```
H' = H − q [S−(H−S)/399] + C(q,2)/26000.
```
A residual point retains frequency ≥s−q: within a removed star at most one containing member can also contain the point outside its line. Keep every original residual member, not just distinct outside traces. Therefore b_0>0 implies h'≥s−q; a cell with H'<S−q/26000 is impossible. Restricted long stars still sum to ≤h'+C(116,2)<h'+.257n.

Normalize residual quartic incidences by b_0^4/24. Noncollinear quadruples contribute at most one. For original lines shorter than 40, use the actual cap a=min(39,A), pair packing and g_L≤b to get at most (a−2)_+(a−3)_+ b/b_0². Nonremoved long lines have length at most min(A,399), so their contribution is at most (h'+.257n) min(A,399)^4/b_0^4 (zero if A<40). For the same incidence count, Jensen applied to (x−3)_+^4 gives the lower (s−q−3h'/b_0)^4/h'^3. Taking the cell's lower b_0, upper h', lower s, and n=26,000 gives the exact certificate: each normalized lower expression increases with n and each upper correction decreases. Both cases check strictly for every non-impossible (cell,q). At q>0 with A<400 the cell is absent by definition of a heavy line.

**Cubic range .02n≤b<.12n.** Use the same cells and q=19 in the overlap bound. All line lengths are ≤A, giving normalized cubic upper ≤max(1,A−1) by pair packing and g_L≤b. Jensen lower (s−2h/b)^3/h² strictly exceeds it in every checked cell. For b<.02n use q=47; since b²≥2s, b>224. With v=bs/h the earlier exact convex cubic comparison gives h³≥s³(s−b)(1−1/v)(1−2/v). The exact scalar certificate at the boundary contradicts the upper h from q=47, using v≥224 S/(47T/46+.47). This exhausts the projected possibilities.

The ambient line is unavoidable, while its projected blocks are impossible. Hence no normalized minimum counterexample occurs at n≥26,000.

## Verification and limits

Run `node frankl-26000-high-mass.js` for the 28 rational high-bridge checks and `python3 frankl-26k-projection.py` for the exact quartic and cubic grid. The latter tests 2,695 and 1,998 surviving quartic cells in the high and low regimes, respectively, and separately rules out 106 and 416 impossible residual cases. The independent projection audit checked the analytical monotonicity and trace multiplicity and replayed the rational comparisons. `Frankl26000Bounds.lean` kernel-checks the sharpened ambient arithmetic and the scaled line monotonicity lemma. The full normalized geometry is written mathematics, not wholly Lean-formalized. No priority or finite search claim.
