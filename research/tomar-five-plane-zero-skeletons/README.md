# Five selected subplanes: exact mixed zero-star reduction

**Progress checkpoint, not a five-plane exclusion.** This records a finite reduction below the conditional upper bound of five for the 40-point maximal arc in a hypothetical projective plane of order 12 containing a subplane of order three. It does not determine whether such a plane, such an arc, or a five-subplane core exists.

In an abstract Steiner 2-(40,4,1) design, select five closed order-three subplanes and assume no line lies in three of the selected members. The depth of an ambient point is how many selected planes contain it; its membership label is their subset of the five names. Distinct labels of depth at least three cannot repeat. Every ambient line meets each selected subplane once or four times, and two subplanes meet in exactly one line. Hence an ambient line has weight (sum of depths) 5, 8 or 11 according to how many selected planes contain it.

## The two remaining five-plane chart types

A selected plane has four matched lines, the distinct intersections with the other four. Its local depth equals one plus the number of matched lines through that point. The three possible local shapes are:

- A: exactly three matched lines concurrent, depth counts (2,7,3,1,0), matched weights 2234 three times and 2333 once.
- B: all four concurrent, depth counts (0,12,0,0,1), matched 2225 four times.
- C: no three concurrent, depth counts (3,4,6,0,0), matched 2333 four times.

Global depth membership counts must be divisible by depth, local counts cannot exceed the global count of distinct points at that depth, and each matched line weight type must occur an even number of times. These conditions leave A^4 C, B^5 and C^5, as also independently checked in ordinary Lean in the companion arithmetic packet. B^5 has one depth-five point and nine zero points. A line through two zeros would have to contain that unique depth-five point; fixing one zero then forces all the others onto the same four-point line, impossible. This leaves A^4 C and C^5. This archive develops the mixed chart only.

## Complete mixed membership chart and fixed internal lines

The global depth counts of A^4 C are (6,11,16,6,1,0) at depths 0 through 5. The sole depth-four point is in all four A-planes. Every A plane has two private singleton points; the C plane has three. A pair of A-planes has a 2234 line, giving two points with each A-pair label. A pair consisting of A and C has a 2333 line, giving one with each AC label. The six depth-three labels cannot be all-A triples because each is distinct from a triple in the depth-four label. They are precisely C together with every two A-planes. MIX5.txt is the resulting complete chart: first the number of planes, then 40 bitset membership labels.

In an A plane, the unique unmatched line through the depth-four point has weights 1124: its total is eight and the other three points have positive depth, summing to four. Its two singleton points are that plane's private twins, and its depth-two point has the AC label because the line is unmatched and the depth-four point sits in all As. Thus four ambient lines are forced. The other three unmatched lines through each singleton are 1223, and the two unmatched lines not through either singleton or the depth-four point are 2222. In C the three singleton pairs force three 1133 lines, and its other unmatched lines are six 1223 lines.

## Fifteen zero-pair lines

Any pair of zero points lies on a line of weights 0014 or 0023: three zeros are impossible since the largest remaining weight is four. An external line partitions the five labels among its points, so the two nonzero labels are complementary. There are exactly three partners of type (1,4), the three C-singletons with the sole depth-four point. There are exactly twelve partners of type (2,3), each depth-three label and either of the two depth-two points of its complementary A-pair label. All fifteen pairs of the six zeros must be matched injectively to these fifteen partner pairs, so every partner is used.

Because the three 0014 lines share the depth-four point, their zero pairs form a perfect matching. Relabel the zeros and C-singletons to fix these three lines in order on {0,1}, {2,3} and {4,5}. The other twelve zero edges form K_(2,2,2). Each depth-three point appears on two such zero edges, which must be disjoint. Thus divide the twelve edges into six disjoint-edge pairs; label them by the six depth-three labels; sort the two identical depth-two twin names by zero edge index for each. The zero matching's stabilizer has order 48, and the A-plane permutations act as S4 on the six depth-three labels. There are 137 raw pair partitions, reducing to 10 unlabelled orbits and 115 labelled assignment orbits under the stated symmetries. orbit_audit.py verifies the last count independently by Burnside's lemma, with fixed-bijection counts computed from cycle types and their centralizers.

## Twelve zero-star lines with singleton partners

Each depth-three point occurs on exactly two disjoint zero-pair edges, covering four zeros. At each remaining zero its unique join has weights 0113, using one singleton from each of its two complementary A labels. Both twin choices must be opposite at the two zeros or the pair of singleton and depth-three point would repeat. Thus there are twelve binary assignments, one for each depth-three point and each complementary A label. For each of the four A labels, its independent singleton twin swap lets one fixed bit be set to zero. Enumerate the remaining eight bits exactly and reject any repeat among all preplaced pairs. zero_fans.py independently exhausts all these literal choices and tests the complete membership conditions for all 31 preplaced lines. Exactly 3,160 pair-consistent seeds survive. This is a census of normalized *partial* seeds, not an assertion of ambient realizability or remaining orthogonality.

## Residual zero-star exact cover

After the prefix, each zero has six remaining singleton partners and twelve remaining depth-two partners. All its six residual lines have weights 0122. These thirty-six lines must use all thirty-six disjoint depth-two pairs in the chart: twelve complementary AA/AA pairs (three label-complement choices, each with two twins on both sides), and twenty-four AC/AA pairs (four AC choices and three allowed disjoint AA labels, each doubled). AC/AC is impossible.

Consequently the remaining rows through zero points must exactly cover 144 prescribed pair columns: 108 remaining zero-to-nonzero pairs and these 36 disjoint depth-two pairs. Candidate 0122 lines also consume two other ambient singleton-to-depth-two pair columns; those must not conflict with any already chosen line or each other. Solving this exact cover would preplace all lines meeting the six zero points before the overall ambient and necessary auxiliary tests. This archive establishes and checks the reduction and orbit counts only; it does not report completion of those larger searches.

## Replay

    sha256sum -c SHA256SUMS
    python3 zero_fans.py

Only Python 3.10+ and the standard library are needed. For the 40-point core and line bounds, see T. S. Tomar, [*Subplanes of order 3 and maximal arcs in projective planes of order 12*, v1](https://hexagonmath.org/2611.00389v1), Theorem A and §§3,7. The absence of an order-12 core at five subplanes remains unproved here, and no absolute bibliographic priority claim is made.

## Companion pure chart and stronger residual quotient

[Pure C5 proof and exact orbit replay](PURE-C5.md) reduces that chart to sixteen coupled Petersen zero-line skeletons. The separate mixed `seed_orbits.py` additionally identifies the remaining stabilizer of each labelled zero-pair assignment and renormalizes its singleton twin bits; it gives 1,844 orbits of the 3,160 already validated 31-line seeds, without excluding any ambient or auxiliary completion. Its exact output is recorded in SEED-ORBITS.log. With Lean 4.27.0, `lean MixedZeroMatching.lean` checks only the raw twelve-edge/137-pairing count; no ambient exclusion is formalized.
