# At distance 158, 35 or more spectral points require a minimum cut of at least nine

Within the weight-136, rank-eight residue of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), the distance-158 relation m+w=43 gives w≤8 for m≥35. A putative spectrum in this range must have minimum cut at least nine. The new exclusion removes minimum size eight; [every smaller size was already excluded](RANK-EIGHT-D158-TWENTY-SEVEN-OR-MORE-POINTS-MINIMUM-AT-LEAST-EIGHT.md). This is an exact integer replay with a mathematical reduction, not a Lean proof or resolution of the conjecture.

## Shared signed moments

For an eight-point short side normalize the affine basis and its signs. Let A be its centered short Walsh transform, T the local correction transform, and σ the scalar phase, so A−3T is σ times a member of {6,−2,−10,−18}. For a local correction count k and q of those located on centered zero cells, the three necessary moments are

`Σ T²=128k,   Σ AT=128(k−q),   Σ σT=16B`

where B is the number of corrections on the phase-support half. On frequencies outside the short hull, A=0 and σT is −2 or 6. A single integer, the number of 6s there, thus gives all their moment contributions. On the hull the replay computes the exact joint moment states rather than testing the three equations independently. It uses each frequency's actual scalar menu, and the necessary residue T≡2−A modulo four. All inputs and totals are integers.

The [rank-three/four local exclusion](RANK-EIGHT-D158-TWENTY-FIVE-POINT-EIGHT-CUT-RANK-AT-LEAST-FIVE.md) transfers: rank three has no local projection, and the only rank-four pins at the larger budget use k=14 and q≥3. This also means a minimum eight-cut needs affine rank at least five at **every** size m≥25, since at m=25 rank four was separately ruled out by exact means. At rank five the joint moment test has no admissible state for k≤8.

## Rank six and seven at these budgets

At rank six, the only joint-moment case with k≤8 and q≤8−k has centered weight 82, k=8, q=0, and B≤2. For an interior radical, both members of an off-hull pair have A=0; their signed correction average cannot vanish and is 2 modulo four. Thus B=2. Its two support sites must have the same low label, because their Walsh sum cannot vanish on any off-hull frequency. As q=0 they have the same centered sign. Their high labels differ, so their contributions cancel on the off-hull half, a contradiction. For a transverse radical the low and high scalar residues are respectively 0 and 2 modulo four, so B is odd and must be one. The paired palette now fixes a necessary menu for each low Walsh value. Across all 35 signed basis-normalized weight-82 charts and 1,435 possible single support corrections, no anchor has even one compatible collection of menus.

At rank seven the centered transform has value 27 on an eight-site affine basis. This gives k≥3, and the centered scalar residue makes k odd. For k=3,5,7, use the affine basis of peak sites as the coordinates of correction signs. The scalar table is invariant under every permutation of these eight coordinates. The exact column multiset enumerations and quadratic phase checks, centered sign alignment and that symmetry leave no local k=3 candidate, one k=5 orbit, and twelve k=7 orbits. At w=6 or 8 there are only three capacity-admissible opposite-mean tests; all fail. Smaller budgets cannot fit k=5 or 7. At the original budget w=18 the same two orbit banks also have no surviving opposite mean, so a rank-seven minimum eight-cut at m=25 would need at least nine local corrections.

Decode and extract [the exact replay](w136-large-d158-min8-w8-complete-0137.tar.gz.b64), then run `bash replay.sh` using Python 3 and a C++20 compiler. For a nine-point minimum cut at w≤8, the same shape and joint-moment calculations additionally force affine rank six or seven. The scalar sieve excludes rank four. At rank five the off-hull ordinary pair forces a nonzero even support count, so B≥2; the exact joint moments then exclude all rank-five charts. A nine-cut of rank six or seven, and larger cuts, are not excluded here.
