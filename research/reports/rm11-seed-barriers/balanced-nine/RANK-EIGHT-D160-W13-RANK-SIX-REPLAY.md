# Rank-six thirteen-correction replay with at most one pair

In the thirteen-correction endpoint of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), any deficient nine-site side has rank six, and its opposite side splits 9/9 along the second normal. This checkpoint excludes **the half-XOR mode at eight and ten local corrections**, under the restriction of at most one collapsed pair. It also completes four of eight half-XOR signed classes at twelve local corrections. The zero-XOR mode is still incomplete. The endpoint and the overall half-distance cap 160 are unchanged, and no Lean verification is claimed.

## Two local phase modes

Normalize the deficient spectral hyperplane to the cut with last bit zero in seven coordinates. In half-XOR mode the XOR of the local spatial corrections is 64; in zero-XOR mode it is zero. For every frequency y, the parity of the negative-count is the negative-sign parity at frequency zero plus the scalar product of y with the spatial XOR. The palette outside the deficient hyperplane forces the outside parity to be ((k−2)/2) modulo two. Thus the lower-hull parity flips exactly in half-XOR mode. Both possible palette orientations are kept in that lower hull. The actual sign is determined uniquely once the signed local transform is known.

The restriction of a rank-six alternating form on seven variables to six variables has rank at least four: deleting its last row and column loses rank at most two. The half-XOR search reconstructs the lower-hull phase with a binary Möbius transform and checks degree at most two and polar rank at least four before lifting. At a full lifted leaf it checks the spatial XOR, all local allowed values, actual rank six and signed pins. The older zero-XOR formula and affine-flag enumeration remain separate.

## Opposite half counts

The original necessary mean-palette intervals give lower and upper allowable occupancy counts per radical pair. If the radical's last bit is zero, each pair lies wholly in one of the two opposite nine-site halves. Sum these lower and upper bounds separately and require each to admit nine. If the radical's last bit is one, retain the earlier overall condition; there is no within-half summation in that case. Partial search propagates only interval bounds over all still possible negative-counts. This does not assert that every passing occupancy profile can be realized.

The controls independently checked 245,760 signed-correction parities, 833 six-variable restrictions of rank-six alternating forms, all 8,128 radical pairs, and the unchanged six-correction zero-XOR controls from the prior fifteen-correction replay.

## Coverage

The scalar bank registers 140 half-XOR and 107 zero-XOR signed rows, each with zero or one occupied paired position. At the archived cutoff there are 154 terminal zero half-XOR and 97 terminal zero zero-XOR driver runs. For half-XOR, normalize the binary relation columns and the sign syndrome by all six invertible maps on the two-dimensional relation space. The independent orbit audit constructs and tests the actual affine map and spectral character for each identified equivalent row. This compresses half-XOR to 2, 5 and 8 signed shapes at local counts 8, 10 and 12. Both pair cases are fully terminal in all 2, all 5, and 4 of 8 shapes, respectively. No unfinished run is counted, and these partial counts do not imply a closure for all rank-six sides.

The raw archive contains only finished zero runs and the two registration manifests. To audit it, extract the archive next to the audit scripts, then run those scripts with Python. For a fresh run, compile `rank-eight-d160-w13-rank-six-split.cpp` in C++20 mode. The arguments are `k occupied_pair extras1 extras2 centered_weight sign1 sign2 flag_constant flag_vector`. Use `R6_TOTAL=13 R6_MAXP=1` in both modes, plus `R6_HALF_XOR=1` and zero flag arguments in half-XOR mode.
