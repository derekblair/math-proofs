# Tokushige length 30: exclude 2+2+1 row sums

An exact computer-assisted subcase exclusion for five-row neutral-block irreducibility at length 30. No Lean claim. This uses the earlier exhaustive four-row length-11 and length-12 neutral-block atlas and the two-eleven-fibres result (which did not require any ambient margin assumptions). Neither the all-equal partition nor any other length is tested here.

## Gauge and phase orbits

Rows A={0,1}, B={2,3}, C={4} have three distinct row sums modulo three, and we label the two size-two classes so their order A,B,C is cyclic. Neutral means flat hue histograms on 3, 6 or 9 columns. A difference bucket collapses its two rows and hence has size at most 11 in an irreducible instance; any pair with two 11 buckets is already excluded. Therefore at length 30 each pair margin is (10,10,10) or a permutation of (11,10,9), with the former precisely when the two row sums agree. A skew margin has F3 sum heavy minus light, since the baseline of ten copies of each residue has sum zero. Orient the eight cross edges A→B, B→C and C→A; their sum differences are +1, so in heavy-centered order the counts are M=(11,10,9).

By independent constant translations gauge the four star edges B→C and C→A to heavy residue zero. The row sums are unchanged because 30≡0 modulo three. The residual four phases H are the heavy residues on A→B, a 2×2 matrix in row-major order. Swapping members of A or B swaps rows or columns of H. Exchanging A with B and negating the five label rows reverses the cycle twice; it leaves all four gauge-zero edges zero and transposes H, without negating the entries of H. Precisely, the new A→B difference on the exchanged pair is minus the old B→A difference and therefore equals the old A→B difference. These operations preserve the type, all pair requirements, and neutrality. Generate the group action by the eight combinations of row swap, column swap and transpose on all 81 matrices: the resulting 21 representatives are searched explicitly. No phase is inferred from an untested orbit.

## Exact fiber compatibility

A heavy edge e of phase h_e defines U_e=x_head-x_tail-h_e=0. It is an 11-column four-row fiber, because its endpoints differ by a fixed translation. Its domain is the 72 weighted atlas templates times 27 possible row translations, expanded by copying the dropped row with its known phase, giving 1,944 distinct states. Two arbitrary distinct heavy edges e,f have exactly nine common normalized types: the two affine equality forms have independent coefficients, since their two-element supports differ. The nine raw instance counts must agree on the overlap, including zero counts.

If heavy edges touch, their 3-by-3 table in centered differences U_e,U_f has margins M=(11,10,9). When heads or tails agree, the signed diagonal U_f-U_e has flat margin because it is a difference within one row-sum class up to shift and sign. Otherwise the edges are consecutive in a directed triangle, whose third edge g exists on the remaining opposite class. With triangle flux F=h_e+h_f+h_g we have U_e+U_f+U_g=-F. Thus the cyclic antidiagonal U_e+U_f=s must have count M[-F-s]. Enumerate all such tables by selecting their first two rows and deriving the last from its column margins, then retaining exactly those with nonnegative entries and the prescribed cyclic diagonal counts. This gives 55 same-class tables and 55,45,55 tables for triangle flux 0,1,2. Their (first row, first column) pairs are a necessary compatibility test for the ordered projections of both size-11 fibers. It supplements the nine raw-count equalities.

## Bounded exact search

Start at edge B0→C. A swap within A is used to reduce first states only when the two rows of H agree, so that this operation fixes the entire phase problem and the first edge. Otherwise no symmetry is applied inside a phase. Each selected fiber filters every remaining domain by exact overlap and applicable touching-edge table compatibility. Choose a shortest remaining domain for the next branch. A selected union is consistent on all raw overlaps; if it exceeds an exact ambient bin or already contains a neutral 3/6 block, it cannot extend to an irreducible full multiset. The neutral oracle uses opposite defects of disjoint marked triples and verifies each reported block literally on all five rows.

All 21 phase representatives were searched with an explicit cap of 3,000 visited nodes per phase. The maximum was 1,140 and no cap was hit. Total 12,297 reached nodes comprised 12,186 at depth one, 101 at depth two and 10 at depth three. Another 53,435 proposed branches lacked a remaining local partner. There were 84 literal neutral-six prunes and 21 ambient-margin overflows. No phase reached a fourth selected fiber or an unresolved terminal. This excludes the 2+2+1 row-sum partition.

## Uncovered types, not used for pruning

If one normalizes by the singleton row C instead, a column not covered by any heavy fiber must have all four coordinates of A/B in {1,2}, because each star heavy phase is zero. Additionally b_j-a_i differs from H_ij on all four cross edges. An independent direct 16-vector enumeration yields exactly the same uncovered counts as the normalized affine-fiber union calculation, for every phase representative. The maximum is seven possible raw types, not sixteen. The search did not reach this residual at all.

## Replay

Use Node to run tokushige-30-two-two-one-control.js with the frozen size-11 atlas JSON as its sole input. Atlas SHA 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77. Source SHA f225fc285248d27f2e159640e23dff8e41404e9cd44f83e6ee93dc637931c298; exact V8 log SHA b29f1c32afd63f45c183d2d3907ab3a53f855cf4ea27a70a53ba98163e21d51f. No claim about the remaining all-equal split.
