# Correction rank nine requires a ten-site cut with at most one pair

For the eleven-correction case at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), an original affine-rank-nine correction set would force **a ten-site spectral cut with at most one collapsed pair**. The earlier reduction could select either a ten- or eleven-site cut. This reduces the remaining rank-nine search to the ten-site signed bank, but does not yet exclude that bank or settle the endpoint. The argument uses exact computer-assisted checks; it is not a Lean proof.

## The exceptional profile

At rank nine, no nine-site cut is possible and at most three directions can carry two or more correction pairs. If there are three such directions, they are the nonzero points of one binary plane, by the [one-relation argument](D160-W11-ALL-RANKS-LOW-PAIR-SHELF.md). If every ten-site cut carried at least two pairs, the ten-cut count could be at most three. The complete anchored two-half screen (cuts 10 through 14) leaves 360 no-nine weight profiles. Only one has at most three tens: (3,71,100,35,46) across smaller sides 10 to 14, with no zero column after translating by the total XOR. Thus its three ten-site normals would have to form a plane.

Translate the total XOR to zero so evaluations are even. In that plane all three weights are ten, and the four spectral cells have sizes (14,5,5,5), the zero cell having size 14 and not containing the origin. For each of the 63 nonzero residual characters, the four extensions have weights 12,14,16,18, hence Walsh sums 5,1,−3,−7. A four-point Walsh inverse gives the cell imbalances. The 14-cell sum is even and belongs to {−6,−4,−2,0,2,4}; the three five-cell sums are odd and of magnitude at most five. The permissible inverse signatures give 16 choices when recorded as the 14-cell sum, the sorted three magnitudes, and the four ambient counts.

The 14-cell contains distinct nonzero points. Its first two Walsh moments and all dual integer coefficients leave five signed weight profiles. A five-cell has affine rank three or four. Over the 63 residual characters its absolute Walsh histograms at 1,3,5 are respectively (48,8,7) and (40,20,3), from the single four-point relation or from affine independence. Enforcing the global ambient count vector and these small-cell histograms by exact bounded integer feasibility leaves just three possible 14-cell profiles and allows at most one rank-three five-cell.

## Exact exclusion of those cell profiles

Normalize an independent six-point basis of the 14-cell in the six-dimensional residual space. The exact finite support search gives 224 presentations under its coordinate-permutation search and 45,360 distinct normalized sets when run without that symmetry. They form a single GL(6,2) class, represented by

`1 2 3 4 8 12 16 21 26 32 38 43 53 59`.

An independent enumeration of all 1,088,640 ordered bases of this representative gives exactly the direct census set, not merely the same count. For the representative, independently test all 595,665 translated five-point sets containing zero. Their absolute Walsh sums are unchanged by translation, so this covers every possible five-cell. The 16 inverse signatures admit just 15 distinct marginal Walsh patterns. Each has seven nonzero characters of absolute sum five, so each would force affine rank three. No triple of the 15 patterns satisfies all joint inverse constraints either. This contradicts the required plane. Hence some ten-site cut has at most one pair.

Decode [the exact replay bundle](w11-rank-nine-ten-cut-1612.tar.gz.b64), unpack it, and run `bash replay.sh` using C++20, Python 3 and NumPy. This replays the three-cell logic and support checks; the bundled anchored profile ledger is produced by the [preceding exact native residual driver](D160-W11-NO-NINE-SPECTRAL-DIAGNOSTIC.md) with cuts 13 and 14 included. No novelty or full-endpoint claim.
