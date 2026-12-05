# Selectable single plus pair, and universal short correlated groups

All statements here are prefix-only for the normalized three rows in the ternary Hamming problem, dimension congruent to one mod three. Mark the extra tested color on a residue-one homogeneous block and the missing tested color on a residue-two block.

## Independent residue-one selectable single and complementary pair

Take distinct fixed types s,a,b of residues 1,1,2 in that order. Let s run independently over three phases while a and b share the same marker color p. In rows two and three the complementary pair contributes a signed unit transfer when its two signature symbols differ and zero when they agree. The single contributes an independent selectable +1. After subtracting the uniform selected baseline the leftover dimension is 3h. Its exact necessary and sufficient balanced-phase bands for this independent prefix pool are row one [h,h]; row two [h−1,h+1] if a,b agree there and [h,h] otherwise; row three [h−2,h+2] if they agree there and [h−1,h+1] otherwise. Necessity follows as each color attains the displayed extrema of the independent signed unit and single extra; sufficiency follows by interval containment.

Independent row translations fix the selectable single's signature to type zero, and simultaneous alphabet negation fixes the representative by using the smaller of a and −a, leaving 28 ordered pairs. The six untouched type residues have 3^6 possibilities of which 243 have sum divisible by three. The exact checker reports:

- Pair agrees on row two (hence not row three): 7 pair representatives, 1,693 of 1,701 residue cases pass. In the eight failures, the residual consists only of three occupied slots on one untouched affine antidiagonal b+c=constant, all carrying residue one or all carrying residue two. This characterization was checked exactly against every passing/failing row in that category.
- Pair agrees only on row three: 7 representatives, 567 of 1,701 pass.
- Pair differs in both: 14 representatives, 1,110 of 3,402 pass.

For a same-row-two failure, forcing row one exact balance means the three nonzero residual distinguished markers (extra or missing) must be a permutation. On their antidiagonal, the row-two and row-three symbols themselves are permutations of opposite parity. Every such marker permutation makes one of these two later rows all coincide after the shifts, violating its ±1 bound. Other patterns pass the exact residue replay.

## Universal when all selected phases share one translation

Now let each selected marker be p+o_j for one common p∈F3 with freely chosen fixed offsets o_j. Set sigma_j=+1 on residue one and −1 on residue two. For row i define the signed deviation vector D_i by summing sigma_j at marker color o_j−s_{ij}. Its sum is s=sum sigma_j. Subtract floor(s/3) from each entry to normalize its total to r=s mod3. Any original balanced phase pool of this form has, for each row, the translated cyclic permutations of this same normalized vector. Complete triples of each selected type and the residue-two reference copies are uniform and factored out. If r=0, the residual dimension is 3h+1; if r=1 it is 3h. Its phase constraints in prefix row index i=0,1,2 are exactly [h−i−min D_i, h+i+1−max D_i] at every color, because the global target rank bands after subtracting the selected uniform baseline are [h−i,h+i+1]. The selected pattern is chosen so its row-one vector is zero when r=0 or a rotating unit when r=1.

For (1,1,2), normalize the missing-marker offset to 0 and try the five ordered extra-offset assignments with at least one zero. This gives a rotating single at row one. Every one of the same 6,804 normalized cases above passes with some offset assignment and balanced residual phases. Thus the independent construction's exceptions do not obstruct a jointly correlated three-phase prefix pool.

The same exact template handles these other short signed patterns:
- (2,2): fix first missing offset zero, choose the other nonzero. Normalize D by adding one in every color. All 5,832 cases pass (eight second-signature choices, 729 residues per choice).
- (1,1,1,1): first extra offset zero, try all other offsets whose row-one multiplicities are (2,1,1). Subtract one from each raw count. All 4,536 cases pass (56 choices for three other distinct signatures, 81 residues per choice).
- (1,1,2,2): first extra offset 0, second w∈F3, the two missing offsets the multiset {0,w} with either pairing. All 13,608 cases pass (168 signature choices, 81 residues each).
- (1,2,2,2): fix the single extra offset zero and try triples of missing offsets with normalized row-one multiplicities (1,0,0); normalization adds one in each color. All 4,536 cases pass (56 signature choices, 81 residues each).

Together with the earlier complementary-pair and equal-residue triple prefix lemmas, and ordinary selectable residue-one single, this gives all nonzero-residue selections of at most four blocks with selected size congruent to zero or one mod three. For each case the finite checker retains actual fixed type indices, removes only multiples of three from untouched types (uniform shifts of the bands), and directly recurses over all three extra phases of each occupied residual slot. Upper-bound pruning is monotone under nonnegative further residue contributions.

In contrast, selected size ≡2 is impossible for this precise architecture: the selected row-one histogram rotates through all three cyclic placements. Its spread must be at most one because the rank-one band has width one. It must therefore have both neighboring values, as its sum is 2 mod3. Every leftover color count is forced to be the same to absorb both values into the width-one band. But the leftover size is 2 mod3, contradiction.

The joint correlated prefix pools contain three phase choices; the independent single-and-pair prefix pool contains nine. No suffix pool safety or full k=11 result follows without a separate exact suffix estimate for the correct law. Reproducible tiny control: short_groups.js; earlier complementary and equal-triple control: phase_asymmetry.js. No new Lean claim.

