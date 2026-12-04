# Two-point cuts force double pairs at nine flips

For [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), the [earlier nine-flip reduction](RANK-EIGHT-D160-NINE-FLIP-TWELVE-SITE-ZERO-PAIRS.md) proves that every ambient direction with smaller side at most eleven has at least two collapsed correction pairs. Here are further necessary conditions at half-distance 160. No flip branch, global bound, or Lean proof is completed here.

Let a selected unpaired direction have twelve-point side A and nineteen-point opposite side B. A nonconstant local cut with at most two points in its smaller cell lifts in two ways. The smaller B cell has at most nine, so one lift has side size at most eleven. That ambient direction must have at least two collapsed pairs. Because the selected starting direction is unpaired, its nine projected correction positions are distinct. Those two pairs project to distinct unordered pairs whose XOR is the local cut direction. This applies to every such two-point cut.

When all nine local corrections are known, test their pair multiplicities directly. With one unknown position it supplies at most one extra pair for each direction; intersect the added-site sets for all directions short by one. With two unknowns, a direction short by two must pair each unknown with a known position, while a direction short by one can also be met by pairing the two unknowns with each other. During local subset enumeration, the pairs in one fixed direction form a matching. Count already complete edges, edges costing one remaining site, and edges costing two; take cheaper edges first for the optimistic capacity bound. A node below the required capacity cannot complete. These tests passed 800 exhaustive matching-capacity and 500 exact completion controls.

## If the original correction support has high affine rank

If the nine original positions contain no affine four-point circuit, all 36 pair differences are distinct. Thus no direction has two pairs, and every side has size at least twelve. The exact length-31 affine MacWilliams census gives 23 admissible weight enumerators with at least **68** directions of size twelve. At least **32** have zero pairs. In this case a selected twelve-point side cannot have a local cut of size two or less. In the exact 592-row signed covering bank, only **three** signed rows survive that geometric test, all on the same unsigned normalized form with extras 57,86,115,124. After the existing scalar and radical screens, ten signed correction-count templates remain for opposite replay.

An original affine rank-seven set has a one-dimensional relation space. If it has any four-point circuit, it has exactly one. Its three pair directions form the nonzero part of a two-dimensional linear space; exactly those three unordered difference values occur twice. At most three directions can therefore have sides at most eleven, and at most 33 directions have any pair. The length-31 exact census with at most three short directions leaves 450 weight enumerators and at least **62** directions of size at most twelve. At least **29** are unpaired and have size twelve. A selected unpaired direction cannot be one of the three circuit pair directions, so projection injects their two-dimensional space. Its local two-point cuts must lie among the three projected nonzero vectors. At most **56** signed rows (including the three with no such cuts) pass this restriction.

For the static counts, feed rank-eight-d160-basis-only-relation-bank.py with arguments 12 7 into rank-eight-d160-w9-high-rank-cut-bank.py with argument no-circuit or one-circuit. For the moment counts run rank-eight-d160-short-shelf-counts.cpp with arguments 31 12 12 or rank-eight-d160-short-shelf-cap.cpp with arguments 31 9 12 3 12, respectively. Their output field subtracting a supplied cap is not the pair-direction count; use the aggregate minima 68 and 62 and subtract 36 and 33 as proved above.

The local replay patches apply in order: after the opposite-subset occupancy driver, use rank-eight-d160-w9-project-two-pairs.py, then rank-eight-d160-w9-two-pair-prefix.py, optionally rank-eight-d160-w9-two-unknown-pairs.py. The geometric screen is enabled only for the selected zero-pair twelve-site nine-flip setting. Opposite replays are in progress.

## Completed count-seven replay

All 187 templates at local correction count seven now reject at zero pairs. The last two are centered weight 69 with extras 15,28,51,83 and signs −,+,+,+, and centered weight 75 with extras 9,14,57,119 all positive. The exact two-unknown completion screen removes all opposite budget candidates in both templates. The other 185 earlier terminal checks match the same signed manifest. This does not exclude the other local counts or nine flips in general.

## Affine rank at least six: exact restriction on double directions

Translate the nine original correction points arbitrarily. The map from the even subspace of F₂⁹ to differences of correction points has image equal to their affine span in translated coordinates. Its kernel R has dimension 8 minus the original affine rank. Distinct correction points exclude weight-two vectors in R. Conversely, any such even relation code is realized by the nine distinct canonical points in the quotient. Two unordered pairs have the same difference precisely when their weight-two incidence vectors lie in the same coset of R. A weight-four relation gives three collisions of unordered pairs, and these are all collisions. The exact checker also verifies that the sum of binomial(m,2) over difference multiplicities m equals three times the number of weight-four relations.

The exact counts below enumerate actual labelled relation codes, not isomorphism-class counts. D is the set of directions having at least two pairs. The final two columns give unchanged data in the original space, before any projection.

| Original affine rank | Weight-four relations | Codes | Size of D | Span rank of D |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 0 | 1 | 0 | 0 |
| 7 | 0 | 93 | 0 | 0 |
| 7 | 1 | 126 | 3 | 2 |
| 6 | 0 | 280 | 0 | 0 |
| 6 | 1 | 2,394 | 3 | 2 |
| 6 | 2 | 2,835 | 6 | 4 |
| 6 | 3 | 1,260 | 7 | 3 |

For the two-circuit row, each circuit supplies the three nonzero directions of a binary plane. The two planes are independent because their combined span has rank four. For the three-circuit row, D is exactly the punctured three-space. Allowing the projection to lower rank, the small-cut directions in any unpaired twelve-site local chart therefore must lie either in a subspace of rank at most three or in the union of two independent planes. This uses the two-lift implication from earlier: each small local cut is the projection of an original doubled direction, not merely a direction with two pairs after projection.

An exact screen of the 592 signed local-chart rows leaves 370: 3 with no cut, 53 whose cut span fits one plane, 132 of cut-span rank three, and 182 with a rank-four cut set in two independent planes. It rejects 222 for all original corrections of affine rank at least six. For the rank-four partition test, one plane must contain two independent vectors of the cut set, so enumerating pairs and testing that the complement has rank at most two is complete. The resulting 370-row bank has SHA-256 `503b2152e762149e7db1d221c75c4ae860c763cbec315704a723782980993f45`.

The relation checker also covers affine rank five: 31,005 labelled codes, at most 13 doubled directions, and maximal doubled-span rank five. The rank-five output is structural data only; it is not included in the rank-six chart filter. Neither the chart filter nor the relation enumeration settles nine flips or the full bound. This is exact external verification, not a Lean certificate.

New replay files: [affine relation profile enumeration](rank-eight-d160-w9-affine-relation-profiles.py) and [rank-six chart screen](rank-eight-d160-w9-rank-six-cut-bank.py). Run the first directly with Python 3; run the second with the existing 592-row signed chart bank on standard input.

### More guaranteed unpaired charts at high original rank

For a fixed original correction profile let d be the number of original directions with at least two pairs, and let P be the total number of distinct pair directions. The number of ambient directions with short-side size at most 11 is at most d, because every such direction requires two pairs. If the profile has c_m directions of pair multiplicity m ≥ 2, then P = 36 − Σ_m (m−1)c_m. These are two distinct budgets. The number of unpaired directions with short-side size exactly 12 is at least the number with size at most 12 minus P: all smaller directions are paired.

The [bucketed exact MacWilliams replay](rank-eight-d160-w9-affine-short-shelf.cpp) enumerates admissible length-31 distributions with minimum short side 9. It records a minimum of the count through size 12 for every exact count below size 12. Taking the minimum over counts at most d and subtracting P gives:

| Affine rank | (d, P) | Guaranteed unpaired size-12 directions |
| ---: | :--- | :--- |
| 8 | (0, 36) | 32 |
| 7 | (0, 36), (3, 33) | 32, 29 |
| 6 | (0, 36), (3, 33), (6, 30), (7, 28) | 32, 29, 27, 27 |
| 5 | (7, 28), (9, 27), (10, 25), (11, 23), (13, 21), (7, 22) | 27, 25, 25, 24, 24, 33 |

Thus at least **27** such directions are required when the original corrections have affine rank at least six, and at least **24** when they have rank five, compared with the unconditional lower bound 14. The statement concerns the original support rank, not the count of correction sites in the selected local chart. It neither establishes that all selected charts have distinct normalized templates nor rules out a support by itself. To reproduce, compile the C++ file and run it with arguments `31 9 12 36 12`. This counting replay is not currently formalized in Lean.

## Exact lift test in the no-original-four-circuit case

An unpaired chart gives distinct projected correction positions x_i. Recovering original positions up to a splitting of the quotient amounts to choosing one binary lift label t_i per point. If the projected pair difference x_i+x_j is repeated by x_k+x_l, the original pair differences can be distinct only if t_i+t_j+t_k+t_l=1. If three pairs have the same projected difference, even this is impossible: only two lift labels for a difference exist. Conversely, a solution to these equations makes *all* original pair differences distinct. Thus binary Gaussian elimination tests the lift condition exactly. It applies to a known subset, and at local correction count eight one can try each of the unused quotient positions for the missing ninth. The local correction bucket is a spectral side, **not** a restriction that its known points share the same physical lift label.

Equivalently, let R be the even relation code of the projected points. The lift labels induce a linear functional on R, and every linear functional on R extends to labels on the full point-index space. The criterion is that all weight-four words of R have value one. The original no-four-circuit support has affine rank at least six because it needs 36 distinct nonzero pair differences. Hence the projection of a nine-point original support has rank at least five; a rank-seven quotient rules out rank eight but this rank is included below as a control.

| Projected affine rank | Labelled relation codes | Codes with a Sidon lift |
| ---: | ---: | ---: |
| 7 | 219 | 219 |
| 6 | 6,769 | 5,509 |
| 5 | 31,005 | 7,560 |

At projected rank five, the surviving codes have exactly three linearly independent weight-four words; there is one permissible functional on the relation code. At rank six, codes with three weight-four words are precisely the excluded ones. The lift test agreed with exhaustive label enumeration on 1,400 deterministic random controls; a separate JavaScript enumeration reproduced the displayed relation counts.

There is also a small analytic rank check for eight projected corrections. A Sidon set of eight original points cannot have affine rank at most five. Otherwise embed it in `F_2^5`. Its indicator Walsh coefficients W have sum of squares 256 and sum of fourth powers 5,632: there are 64 ordered pair collisions at zero and four at each of 28 nonzero pair differences. Remove the trivial coefficient 8 and divide the remaining coefficients by two. For the resulting 31 integers the sum of squares is 48 and the sum of fourth powers is 96. Their difference is 48, too small to admit absolute value three or more. Absolute value two then occurs four times and absolute value one must occur 32 times, more than the available 31 coefficients. Therefore eight projected corrections must have affine rank at least five if an original Sidon lift exists.

The [lift driver patch](rank-eight-d160-w9-sidon-lift.py) and [controls](rank-eight-d160-w9-sidon-lift-controls.py) distinguish this necessary condition from opposite-spectrum feasibility. Seven of the ten conditional no-circuit templates have terminal zero opposite means; the three remaining counts 4, 6 and 8 are not claimed closed. The new filter and census are exact external work, not a Lean proof.

## The unconditional guarantee increases from fourteen to twenty-four

The only original affine rank not handled above is four: the nine distinct correction points require rank at least four, and nine points have rank at most eight. In the rank-four case, translate into their 16-point linear span U and write E for the seven-point complement. For each nonzero d in U the eight unordered d-pairs partition U. Let a count those fully in the correction set, b those fully in E, and c the mixed pairs. Then 2a+c=9 and 2b+c=7, so a=b+1. In particular all 15 nonzero directions of U are paired, and its doubled directions are exactly the ordinary pair differences of E. There can be at most 15 doubled directions. The short-side census through d=15 gives at least 42 directions of size at most twelve; removing at most 15 paired directions gives at least **27 unpaired directions of size twelve**. Direct enumeration of all 11,440 nine-subsets of the four-space checked the complement identity; the doubled-direction counts are 7, 13 and 15 with frequencies 240, 6,720 and 4,480 respectively.

A second consequence is useful for the low-rank cases. For any affine rank r, U contains at most 2^r−1 nonzero directions, and a direction outside U has no correction pair. Therefore subtracting 2^r−1 from the minimum number through size twelve is a lower bound on unpaired size-twelve directions *outside* U. Projection along any such direction injects U, so it preserves the original correction rank, pair multiplicities and all affine relations. In particular there are at least **14 rank-preserving charts at rank five**, and all at least 27 unpaired charts at rank four are rank-preserving.

| Original affine rank | Guaranteed unpaired size-12 charts | Guaranteed outside the correction span |
| ---: | ---: | ---: |
| 4 | 27 | 27 |
| 5 | 24 | 14 |
| 6 | 27 | 0 |
| 7 | 29 | 0 |
| 8 | 32 | 0 |

Thus every putative nine-flip configuration at half-distance 160 has at least **24 unpaired twelve-site directions**, replacing 14 without an extra rank hypothesis. These are distinct ambient directions, not necessarily distinct normalized templates. The [all-ranks replay](rank-eight-d160-w9-all-ranks-unpaired.py) reads the bucketed shelf output from the preceding C++ checker. This improves a necessary structural bound, not the overall distance cap or the Lean status.

### A remaining count-six template is ruled out

With six projected corrections known, choose a required direction with the largest deficit in its two-pair requirement. If the deficit is two, three unused positions must supply either two known–unknown pairs or one known–unknown pair plus an internal pair of the two other unused positions. If the deficit is one, it suffices to branch on one known–unknown or one internal pair. In every branch check all directions on the completed set. These cases are exhaustive, since no three unused positions can supply two disjoint internal pairs in one direction. Taking all unused quotient positions, without occupancy restrictions, is a safe relaxation. A separate 1,600-case differential test against all three-subsets agreed.

For extras 9,14,57,119, signs +,−,−,+, centered weight 78, and correction count six, the required local directions are 6,48,64,126. The [three-unknown driver patch](rank-eight-d160-w9-three-unknown-pairs.py), applied after the two-unknown patch, produced exactly 117,939 search nodes, 2,464 surviving scalar placements, and 904 rank-six phases. None passed the signed pins. The terminal opposite budget and mean totals are both zero at zero pairs. For replay enable `R9_PROJECTED_TWO_PAIRS=1` and pass arguments `9 6 9 14 1 -1 0 57 -1 119 1`. This does not close the other weight-78 count-six template, whose local chart has no two-point cuts.

## A partial correction support confines the doubled directions

Let X be the k known projected correction sites in a selected twelve-site unpaired chart, let W be their affine difference span of rank t, and let m = 9−k. Translate X into W. Consider the images of the m remaining correction sites in the quotient by W.

* If these m quotient vectors are independent, their pair sums and the individual vectors are all distinct and nonzero. A pair involving two remaining sites has its own quotient difference. A pair involving one known and one remaining site can take an exact difference at most once for that remaining site, since the known sites are distinct. Therefore **no doubled projected direction is outside W**.
* If the quotient vectors are dependent, the full projected difference span has rank at most t+m−1. This span contains W and every doubled projected direction.

In either case the span of W together with the doubled projected directions has rank at most t+m−1 when m≥1. In particular when t+m−1≤6, enumerate the hyperplanes of the seven-dimensional quotient chart containing W. At least one contains every actual doubled projected direction. A direction outside the particular hyperplane cannot lift to a doubled ambient direction. Both lifts therefore have smaller side at least twelve. At every direction annihilating the opposite radical, this raises the required occupancy of each opposite cell from 9−a to 12−a, where a is the smaller count in the local cut. The replay accepts if any candidate hyperplane passes all necessary tests; it never requires one chosen normal to work for all candidates.

For the common weight-78 chart with extras 57,86,115,124 and signs +,+,−,−, the local ternary support has XOR zero, so the selected correction set does as well. Four distinct points with XOR zero have affine rank two. Six distinct points with XOR zero have affine rank four: a rank-three six-set would lie in an eight-point affine three-space whose total XOR is zero, but the two omitted points have nonzero XOR. Both counts therefore give t+m−1=6. There are 31 candidate hyperplanes at count four and seven at count six. This only restricts opposite feasibility; the replays for this common chart are still running. The dimension lemma passed 3,997 randomized exact checks spanning both independent and dependent cases.

For any k, the simpler direction-specific test counts h projected pairs among the known corrections. One additional point creates at most one new pair in a fixed direction, so if h+(9−k)<2, both ambient lifts have minimum smaller side twelve, without using any hyperplane. The [directional occupancy patch](rank-eight-d160-w9-directional-minimum.py) implements this test; the [support hyperplane patch](rank-eight-d160-w9-support-hyperplanes.py) optionally adds the case split above.

The exact count-nine replay for extras 9,14,57,119, all positive, weight 75, is terminal. With the projected double-pair filter and directional occupancy patch enabled it checked 9,731,622 search nodes and found zero scalar placements, so the opposite occupancy rule was not needed for this template’s rejection. Replay arguments: `9 9 9 14 1 1 0 57 1 119 1`.

### Independent shape coverage for rank-preserving charts

The [direction embedding replay](rank-eight-d160-w9-preserved-direction-embedding.py) quotients labelled relation codes by their nine-point coordinate permutations, using all eight adjacent transpositions. It derives each doubled-direction set in quotient coordinates and tests whether the local cut set embeds linearly and injectively into it. Images of a basis of the local cut span are enumerated; every determined vector is checked immediately. This is exact for the direction-set compatibility test, not for opposite-spectrum feasibility.

| Preserved correction rank | Labelled codes | Permutation orbits | Signed charts passing |
| ---: | ---: | ---: | ---: |
| 5 | 31,005 | 6 | 552 of 592 |
| 6 | 6,769 | 6 | 370 of 592 |
| 7 | 219 | 3 | 56 of 592 |

These counts independently reproduce the coarser rank-based screens; they are not extra exclusions on top of them. On 900 finite controls the embedding test agreed with exhaustive full linear-map enumeration. None of this closes nine flips, changes half-distance 160, or certifies Lean.

### All local-count-nine templates reject

A fresh coverage audit matches each of the 832 high-count manifest rows to terminal zero-pair output only when the full ordered extras, signs, centered weight and correction count agree. The remaining count-nine template, extras 57,86,115,124 with signs −,−,+,+ and weight 87, terminates after 23,125,317 search nodes and 1,470,404 scalar placements; none has the required rank-six phase. Signed pins, opposite budget and opposite means are all zero. It uses the projected pair-capacity prefix driver and the same count-nine zero-pair interface, with arguments `9 9 57 86 -1 -1 0 115 1 124 1`.

The audited counts are 233 of 234 at local count six, all 187 at count seven, 222 of 223 at count eight, and **all 188 at count nine**. The only two unfinished rows in this high-count manifest have the common extras 57,86,115,124, signs +,+,−,− and centered weight 78, at counts six and eight. This coverage statement does not include the separate low-count manifests.

## Lower-count zero-pair coverage and exact completion of the pair constraints

A fresh row-by-row audit of the separate low and middle banks found 104 of 105 terminal zero-pair replays in the low bank (counts one through three) and 175 of 305 in the middle bank (counts four and five). A prior replay with a wider pair cap is accepted only if the full ordered template key agrees and it has a unique terminal zero-pair line with zero opposite means. The missing count-five rows, 128 after audit, were queued at cap zero and ambient minimum nine. The first 27 distinct rows now have terminal zero opposite means. The high bank’s two weight-78 residual rows are separate.

For a selected low-count chart requiring doubled directions, an exact completion routine avoids blindly enumerating all unused site subsets. At any node choose an unmet direction, which requires one or two more matching edges. Enumerate all choices of exactly that many unfinished edges within the remaining site budget, add their missing endpoints, and recurse. Edges for a fixed direction form a matching, so their endpoint costs add. If an actual completion exists, it contains such a choice at each node. Conversely, once every requirement passes, the selected sites can be padded to nine distinct quotient sites, since each pair condition is monotone. This proves exactness for the **relaxed projected pair condition**, not equivalence to the original Fourier problem. A memo records failed selected sets, and the pivot direction minimizes the number of feasible edge choices. Exhaustive completions on 1,200 separate small controls agreed (641 feasible and 559 infeasible). The [driver patch](rank-eight-d160-w9-exact-projected-completion.py) can run before the opposite feasibility check.

The three low-count residual templates have also been reduced to signed affine orbit representatives using the existing audited automorphism procedure. For extras 9,14,57,119 the local count-three all-positive row goes from 128 budget candidates to 4 representatives, and the count-four +,−,−,+ row goes from 1,172 to 47. For the weight-78 count-four common chart with extras 57,86,115,124 and signs +,+,−,−, 3,864 budget candidates reduce to 27 representatives. These are exact covering reductions. The direct replays are still running, and no conclusion about those three residual rows or the overall nine-flip branch follows from the compression alone.

### Exact compression of the remaining common count-six chart

In the weight-78 common chart with extras 57,86,115,124 and signs +,+,−,−, the count-six local budget census has **171,712 distinct placements**. The 192 signed automorphisms collapse them to **920** representatives. These are budget-compatible local placements, not evidence that their opposite spectra are possible.

The [orbit-once checker](rank-eight-d160-w9-orbit-once.py) applies the full group to a single present member of each orbit, intersects with the exact observed budget keys, and marks precisely those keys covered. This intersection matters because the original placement driver already prunes equivalent positive prefixes. Iterating observed keys in lexicographic order chooses the same least present representative as the previous implementation. Sorting by the least image in each full orbit gives the same manifest ordering. Byte-for-byte comparisons with the preceding method passed for both four-cut low templates and the common count-four template. The group application count on the common count-six chart decreases from 171,712 × 192 to 920 × 192; this is a work reduction in this checker, not a claim of a new best general orbit algorithm. Exact opposite replays remain required.

### Count-eight common chart

The same exact orbit-once procedure compresses the common chart at count eight from **1,079,472 distinct local budget placements to 5,680** exact representatives under the same 192 signed automorphisms. There are 9 classes contributing 48 observed placements, 102 contributing 96, and 5,569 contributing 192 (their sum is the original count). The ordered representative manifest has SHA-256 `7f5b530519b4b8bffb9abe899656c4d1b890fb9191cc0adcecc2508d1c60b5f8`. The common count-six and count-eight manifest covers remain opposite-replay obligations, not solved templates.

## Couple opposite occupancy with the Walsh orientation

The mean-only replay previously intersected two separate relaxations: a mod-four parity lift of the antisymmetric spectrum, and cell occupancy intervals computed without using which orientations permit which occupancies. At a fully assigned mean, this loses an exact dependence.

Index the four palette values by 0,1,2,3 in decreasing order. A spectral point is occupied precisely at index 1 or 2. For a radical pair write j for the sum of its two indices and u for the high bit modulo four of their signed difference (the mod-four Walsh orientation variable). The following occupancy table follows by checking the 16 pairs of indices:

| j | Number of occupied points in the pair |
| ---: | :--- |
| 0 or 6 | 0 |
| 1 or 5 | 1 |
| 2 or 4 | 2−u |
| 3 | 0 or 2 |

The sign of the difference cannot alter the high bit at even j, so no orientation convention changes the 2−u entry. In particular, for an orientation satisfying the binary Walsh equations, the total occupancy is a now-fixed base count plus twice the number of active j=3 pairs. The prescribed total determines that number exactly. For each cut annihilating the radical, each pair stays in one cell. If cell i has base b_i and can activate at most t_i extra pairs, then both lower bounds L and the total are covered only when there exist integers z_i with `0 ≤ z_i ≤ t_i`, `b_i+2*z_i ≥ L`, and `z_0+z_1=(total−b_0−b_1)/2`. This is a two-bin integer interval. Passing every cut separately is still a relaxation; this checker never claims a common full spectrum exists.

The [orientation occupancy patch](rank-eight-d160-opposite-oriented-occupancy.py) row-reduces the existing mod-four equations and enumerates every orientation when the free dimension is at most twelve. If the dimension is larger, it falls back to the previous consistency test. The new test matched all 32 signed palette-pair table cases, 2,600 independently enumerated cell-count cases, and 1,000 exhaustive small affine orientation systems. In 426 of the last controls, the parity system alone was consistent but no orientation had the required total.

The count-eight common manifest is now being replayed in disjoint 240-key shards with exact advertised-key checking, the directional lower bound and this orientation filter enabled. At count six, the first two 400-key shards had terminal zero opposite means; the remaining 120-key shard is separate. The method is exact external work, not an end-to-end Lean certificate or a complete bound.

### Complete local count-eight replay

All **5,680** representatives in the count-eight weight-78 common chart now reject. The 24 direct shards partition the manifest exactly (23 shards of 240 and one of 160). The audit requires a matching advertised-key set and one terminal `p=0 budget=<shard size> means=0` in every shard; no partial or overlapping output is counted. The replay enables the directional occupancy test and the coupled orientation test, using arguments `9 8 57 86 1 1 0 115 -1 124 -1`.

This closes local **count eight** at zero pairs, with all 223 templates rejected. In the high-count manifest, only the common count-six row is still open. The separate low and middle banks are not covered by this closure. The half-distance cap stays at 160.

### Occupied-support parity before the leaf

The table above also provides a necessary binary equation before a mean vector is fixed. Each orientation variable contributes its own high bit to occupancy parity if the mean index is 2 or 4, a constant one for indices 1 or 5, and zero for indices 0, 3 or 6. If every remaining mean candidate at a frequency gives the same one of these three functions, the sum of the functions must equal the fixed opposite support size modulo two. An unavailable high bit is zero, so the variable and constant-zero functions coincide there. The [partial parity patch](rank-eight-d160-opposite-occupancy-parity.py) inserts the equation when it is determined, and otherwise leaves the previous search unchanged. At a complete mean it inserts the equation before the free-dimension cutoff, so even a high-nullity case can be rejected by parity alone. It preserves the exact interval and explicit lift checks when enumeration is affordable.

The patch compiled. Over 3,000 randomized partial domains, 2,075 produced a determined row; direct evaluations agreed on all 41,500 sampled assignments for those rows. The other domains conservatively kept the earlier search. The additional equation is being replayed on the hard count-six tail; its terminal result is still pending.

## Sparse doubled cosets for the surviving count-six circuit

The six distinct known projected sites of the common count-six chart have XOR zero. They are Sidon: a repeated pair difference would give a four-site zero XOR, and the complementary two distinct sites could not also sum to zero. Their affine difference span W has rank four. After translation they are equivalent to `{0,1,2,4,8,15}` in the binary four-space.

For a nonzero coset mod W, a doubled direction must come from cross-pairs to the known affine component or from pairs of the three new sites. The following cases give exact necessary shape conditions:

* With one occupied outside coset used by two or three new points, doubled directions can occur in that coset alone. For three new points in the same coset, each pair of new points can give at most two doubled directions, since their difference appears as a known difference at most once. Thus there are at most six. With two new points in one outside coset and one new point inside W, the cross-pair count is obtained by adding the new inside point to the known six. If the third new point is instead in a second outside coset, the doubled directions are a subset of the same-coset three-point possibilities.
* With three distinct nonzero outside quotient classes, doubles outside W occur only when the three classes sum to zero. There is at most one in each of the three classes: it is the exact difference of the other two new points. In particular, three forced directions in distinct cosets must themselves have XOR zero, not just zero XOR after projection mod W. Zero or one exterior new point never produces an exterior double.

For a cut where the opposite margin required by the size-twelve floor fails, but the size-nine floor still holds, the local projected direction is forced doubled. The [coarse coset screen](rank-eight-d160-w9-sparse-double-cosets.py) applies the necessary sparse pattern above to these forced directions. The [exact single-coset refinement](rank-eight-d160-w9-exact-double-coset-shapes.py) enumerates the normalized two-plus-one and three-in-one patterns inside W and checks containment of the forced directions; it also tests exact XOR in the three-coset case. This uses only bounds on current candidate occupancy; it does not assume the actual opposite spectrum.

The [independent exhaustive control](rank-eight-d160-w9-double-coset-controls.py) checks all 295,240 triples completing the canonical six-point circuit. The observable outside patterns have (nonempty cosets, doubled directions) equal to (0,0), (1,2), (1,4), (1,6), or (3,3), with counts 191,528, 85,680, 5,600, 1,680, and 10,752. There are 4,137 admissible forced subsets of one coset, of which only 240 are six-subsets. Independent JavaScript enumeration recovered the same counts. The hard-tail replays remain in progress.

## Independent-cut exact completion by cube components

The four required doubled directions of the lower-count chart with extras 9,14,57,119 are 6,48,64,126, which are linearly independent. Their eight connected components are four-dimensional cubes in the 128-point quotient. This replaces the generic projected completion branch search for these templates.

For each cube, enumerate possible supersets of the already-known sites in that cube, at most 2^16 subsets. Record the minimum selected size for each vector of four edge counts, truncated coordinatewise at two. Fold the eight tables with coordinatewise capped addition and addition of selected sizes. The all-two state is feasible precisely if its minimum size is at most nine. The proof uses that each matching edge lies entirely in one component, and that an at-most-nine solution pads to nine without losing pairs. This is exact for the relaxed projected completion test. The [driver patch](rank-eight-d160-w9-independent-cube-completion.py) caches local tables and falls back to generic exact search for dependent or more than four required directions.

The [independent reference](rank-eight-d160-w9-independent-cube-controls.py) passed 800 exhaustive small controls. It leaves all four count-three representatives and **13 of 47** count-four representatives after projected completion; 34 of the 47 reject before opposite spectral feasibility. The remaining representatives still require opposite replays. No overall bound or Lean status changes.

### Middle bank checkpoint

The short time-boxed queue checks only exact zero-pair template keys and records a timeout separately from a rejection. Combining its terminal results with the original lanes gives **125 distinct additional count-five rejections** since the previous 19. Each counted result has exactly one terminal zero-mean line, and the lanes are deduplicated by the complete key. The audited coverage is now 300 of 305 in the middle bank: two count-four rows and three count-five rows remain. The count-five residual extras are 15,28,51,83 with signs −,+,+,+ and weight 69; 23,94,111,113 with signs −,−,+,− and weight 75; and 9,14,57,119 all positive with weight 75. No timeout is counted as a terminal proof.

The corrected cube driver compiles; the independent completion certificate and its 34 count-four exclusions are unchanged. Across the three separately audited local banks the counts are 104 of 105 low, 300 of 305 middle, and 831 of 832 high, leaving seven template obligations. These are local zero-pair chart results only.

## Link the opposite mean search to the projected correction sites

At zero collapsed pairs, every projected correction has a nonzero small centered value. In the ordinary mean enumeration the P segment consists of positions in the complementary Walsh-support half where the small centered value is nonzero and the position is not an already known small-side correction. The opposite-row correlation derivation gives an exact interpretation there: a selected P bit is an opposite-side correction; a rejected P bit is not. In contrast, the Z segment represents sign reversals at small centered zeros and does not add correction positions. This follows from the zero-pair [opposite correlation construction](RANK-EIGHT-D164-SEVEN-FLIPS-EXCLUDED.md): in that half every actual opposite correction contributes its unique two-unit loss at its P position, and each Z loss is a separate sign reversal. The unexposed other half can still hold corrections.

Two refinements use this information only when the mean search state already exposes it:

1. The [linked cube completion](rank-eight-d160-w9-linked-cube-completion.py) takes the old local corrections and selected P positions as fixed, and excludes the rejected P positions and centered zeros from the allowed completion. Cube component tables depend on both the compulsory mask and the allowed mask. One thousand exhaustive finite controls agreed with the [independent implementation](rank-eight-d160-w9-linked-cube-controls.py). Restricting to centered nonzeros alone still leaves 4 and 13 low E9 candidates, respectively; any further exclusion must use the opposite choices.
2. The [linked directional pairing test](rank-eight-d160-w9-linked-directional-pairs.py) uses the same fixed and allowed sets. In a specified direction the projected pairs constitute a matching: each edge needs zero, one or two additional positions. Taking the cheapest edges first computes the exact maximum number achievable with the remaining budget in that direction. If it is below two and opposite cell bounds already make a size-twelve floor impossible, reject the branch. One thousand four hundred exhaustive finite matching controls agreed. Directions tested separately remain a relaxation.

Both drivers compiled; the remaining low and common count-six runs are not terminal. Separately, the count-six key `7 11 43 53 97 115` rejected in all eight disjoint three-bit opposite-prefix shards under the exact sparse-coset driver. Each shard records the same advertised key and one terminal zero-mean line. This adds one distinct terminal key to the two previously complete 400-key shards: **801 of 920** common count-six representatives are verified terminal, with no partial logs counted. No template-bank total or overall cap changes at this checkpoint.

## Exact quotas from opposite mean moments

Write the j-th normalized mean index as `j_y = (6−z_y+2L)/4 − n_y`, where L is the fixed number of selected loss sites, z_y the frozen root value at y, and n_y the number of selected sites in its negative-character cut. The prescribed sum J of the mean indices is equivalent to an exact weighted quota on the selected sites: each site has weight equal to the number of negative cuts containing it, and the target is `Σ_y (6−z_y+2L)/4 − J`. Double-counting the cut–site incidences proves equivalence. The [quota driver](rank-eight-d160-opposite-weighted-mean-quota.py) checks a single weight class outright, converts two classes to exact cardinality quotas, and falls back conservatively otherwise. With two classes it also bounds the remaining ordinary-correction count within each class. The identity agreed in 1,000 exact controls. No speedup is claimed for cases in which all weights are equal.

Another [driver](rank-eight-d160-opposite-exact-mean-moments.py) replaces a small partial moment box by exact joint reachability. Given allowed j indices at each frequency, subtract the least available index and its square, then convolve disjoint per-frequency choices in the two coordinates Σj and Σj². For an allowance of at most 12 ambiguous frequencies the changes fit in a 73 by 433 bit table. Parseval requires `16*Σj² = E − 36*64 + 48*J`, where E is the attainable mean-square energy for some remaining ordinary-correction count. Thus reject if no E in that exact finite allowance reaches both totals in the table. This is still conservative about correlations between separate frequency domain choices. One thousand exhaustive small controls matched the table; among sampled targets that passed the former moment boxes, 154 were reachable and 544 were not.

Both drivers compiled and are in replay. The linked directional-pair driver also now initializes the directional floor before checking the flag dependency; the corrected invocation has entered its advertised-key checks. No previously aborted run is counted.

### Common count-six coverage

All ten keys in the designated hard-tail manifest now have agreeing advertised-key and terminal zero-mean records under the sparse-coset driver. These ten are disjoint from the two verified 400-key shards. Together they cover **810 of 920** representatives. The separate 110-key complement is in replay; no partial output is counted. There are still seven unresolved local templates across the low, middle and high banks, and the half-distance cap remains 160.

### Complete local count-six and high-bank replays

The remaining common chart at count six now rejects on **all 920** representatives. The terminal evidence consists of two 400-key direct shards, the disjoint 10-key sparse-coset tail, and two additional disjoint 55-key sparse-coset shards. For each of the five logs, the audited advertised-key set equals its assigned shard exactly, and the unique terminal mean count is zero. Their exact set union equals the ordered representative manifest with SHA-256 `ec125c3d4efd5ff57d1d7088b414262cddbf0b7babb9e08d0c5c63d385e0eba1`. Smaller staged prefix proofs are not needed to complete this union.

With this last chart the **entire 832-row high-count bank** rejects: 234 at count six, 187 at count seven, 223 at count eight, and 188 at count nine. This leaves one low and five middle templates, six in all under the current bank audit. The nine-flip branch, the end-to-end Lean claim, and an improvement of the overall half-distance cap are all still open.

### Kernel-checked arithmetic

[OppositeMeanMoments.lean](../../../../lean/Mathproofs/BalancedNine/OppositeMeanMoments.lean) independently proves the exact column-weight identity, the accumulated square identity for the mean indices, and the complete finite palette occupancy table for either sign of the difference. The finite table uses ordinary kernel reduction. The [strict replay log](OPPOSITE-MEAN-MOMENTS-LEAN.log) records exit zero with trust level zero and warnings treated as errors on Lean 4.35.0 and pinned Mathlib. Only standard axioms are used, and the palette table is axiom-free. This certifies the arithmetic components, not the C++ branch certificates or the full nonlinearity result.

## Rank six is impossible without an original four-point circuit

In the no-original-four-circuit branch, all 36 pair differences are distinct, the global smaller-side minimum is twelve, and there are at least 32 unpaired directions whose smaller side has twelve sites. The earlier rank-seven chart sieve leaves ten signed correction-count templates. Eight now have terminal no-circuit replays; the ninth is covered by the unconditional high-count bank. The only remaining template for any such direction is local count four, extras 57,86,115,124, signs +,+,−,−, centered weight 78.

For this chart the local centered support has XOR zero. The forced correction-XOR equation therefore says that the four distinct projected corrections also sum to zero. Their four original positions sum to either zero or the quotient direction v; the former is excluded by the no-circuit assumption. Thus every one of the at least 32 unpaired twelve-site directions is a four-subset sum of the original correction support. In particular it lies in the linear difference span U of that support. If U has rank six, it has only 63 nonzero directions, of which 36 are already occupied by the distinct pair differences and hence are not unpaired. This leaves at most 27, contradicting 32. Rank less than six is already excluded by the same pair count. Therefore an original no-four-circuit support must have rank at least seven. This does not exclude rank seven or eight.

Projection along any such surviving v drops rank by exactly one (v is a nonzero element of U), so the projected nine-point support has rank at least six. The [conditional rank-link patch](rank-eight-d160-w9-sidon-four-rank-link.py) checks this necessary rank on mean assignments together with the Sidon lift equations; it keeps all possibilities in the unexposed opposite half. The [exact quotient census](rank-eight-d160-w9-sidon-four-sums.py) also records possible unpaired four-subset-sum directions: 126 at rank eight; 81 at rank seven with a weight-six relation (51 single and 30 double representations); and 91 at rank seven with a weight-eight relation (56 single and 35 double representations). The counts follow by identifying even incidence vectors modulo the relation code and removing the weight-two cosets. Python and JavaScript agree. These are upper bounds on candidate directions, not claims that they all give the required spectral split.

### One more lower-count template is terminal

The count-four chart with extras 9,14,57,119, signs +,−,−,+ and centered weight 78 now rejects on all 47 exact orbit representatives. The linked cube driver checks every advertised key before applying the geometry. Thirty-four fail projected completion; all remaining opposite replays reject. The terminal line is `p=0 budget=47 means=0`, and the manifest SHA-256 is `ae77c509715533581f9b12af49d2e845dc9b034cc76fb85b2a215b3671139f1d`. Thus the middle bank is now 301 of 305, the low bank 104 of 105, and the high bank 832 of 832: **five local templates remain**. These are the common count-four row and the three residual count-five rows from the middle bank, and the count-three all-positive 9,14,57,119 row from the low bank.

The [adaptive-prefix patch](rank-eight-d160-opposite-adaptive-prefix.py) partitions a replay by the first actual unforced search decisions instead of a fixed list of positions. Forced moves do not spend a prefix bit; a terminal node reached early belongs only to the zero extension of its actual decisions. This is a disjoint exhaustive partition, checked on 1,000 independent finite trees with 11,993 leaves, including 2,665 early leaves. The remaining replay batches are in progress. The overall half-distance cap remains 160.

### Spanning three-cuts strengthen rank at least seven to rank exactly eight

In the same no-original-four-circuit branch, choose an unpaired size-twelve direction v. The single remaining normalized chart has 16 local directions whose smaller cell contains three sites. They include 1,2,4,8,21,33,66, which are independent in the seven-dimensional quotient. For each such local direction, the opposite size-nineteen side has a cell of size at most nine. One ambient lift therefore has a side of size at most 12, hence exactly 12 by the no-circuit floor. If the local direction were outside the image of the original correction span U, both ambient lifts would be outside U (because v lies in U). Both would then be unpaired, since all original pair differences lie in U. The size-twelve lift would be an unpaired direction outside U, contradicting the four-subset-sum requirement above. It follows that all 16 local three-cut directions lie in the image of U. They span dimension seven, so U has dimension eight. This rules out rank seven as well as rank six. The no-original-four-circuit branch now requires the nine original sites to be affinely independent.

For this residual rank-eight case, project along the sum v of the four known correction points. Their projected affine plane has difference span W of dimension two. The other five projected points occupy a basis of the five-dimensional quotient by W: the full projected rank is seven and these five are the only possible remaining contributors. All ambient size-twelve directions are either pair differences (if paired) or sums of four original points (if unpaired). In the quotient by W, any projections of these sums have basis-coordinate weight at most four. In a weight-four coset they have exactly one possible direction, namely the sum of those four specified outside points; in the weight-five coset there is none. Thus at least **19 projected directions** cannot lift to a size-twelve direction (15 from the five weight-four cosets and 4 from the weight-five coset). This yields a size-thirteen floor on both ambient lifts of those directions. In particular neither of these impossibilities can occur in a local three-cut direction.

The [exact basis and offset census](rank-eight-d160-w9-sidon-rank8-three-cuts.js) enumerates all 83,328 unordered bases of the five-dimensional binary quotient. It discards a basis if the weight-five coset contains a three-cut direction or a weight-four coset contains more than one. Where a weight-four coset contains a three-cut direction, it forces the corresponding sum of four offsets in W. For each of the four possible total offsets, the constrained offsets are individually determined, and a four-state XOR count handles the remaining independent offset domains. The centered nonzeros supply the allowed points for each domain. Across the 27 local count-four charts, 9,508,003 relaxed completions remain; none of those 27 charts is rejected by this root test alone. The conditional rank-link driver now requires projected rank seven, not merely six. This does not yet close the no-circuit branch.
