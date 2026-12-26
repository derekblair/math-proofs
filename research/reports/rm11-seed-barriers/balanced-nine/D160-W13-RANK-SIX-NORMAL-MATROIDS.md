# Rank-six normal span leaves five possible normal-set types

At original correction rank six in the thirteen-correction half-distance-160 branch of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), suppose the nine-site normals themselves span six dimensions. There are then at most **eight** such normals. More precisely there is one possible type for six normals, two for seven, and two for eight. Here a type means a binary linear-coordinate class surviving the correction-set and spectral-geometry tests, not a realizable solution. The span-five alternatives and the full conjecture remain open; there is no Lean verification yet.

## Catalogue the abstract normal sets

For a set H of m distinct nonzero vectors spanning six, its binary relation code has dimension m−6. Enumerate it in systematic form, keeping the six other columns sorted. A valid code has no relations of weight one or two. Any two nonzero distinct relations have union of supports at least six, because five high normals cannot lie in a three-space. There is at most one relation of weight three, by the [one-line restriction](D160-W13-NINE-NORMALS-WITH-SPAN-SIX-HAVE-AT-MOST-ONE-LINE.md).

A permutation of the normal labels is a permutation of the columns of the relation matrix. Changing its row basis is an invertible transformation of those columns. Quotient the column multisets by all such invertible transformations; this exactly classifies the unordered six-dimensional normal sets. It gives 1, 5, 12, 22 and 41 types for m=6 through 10. Counts beyond ten are already ruled out by the [rank-six cap](D160-W13-LOW-RANK-NINE-CAPS.md).

## Require a correction support

Count correction differences in all 36,288,252 normalized rank-six sets of thirteen distinct correction points. A nine-site normal must occur as the difference of at least three correction pairs. Among the resulting supports of such differences that span six, the only sizes are six and fourteen; the latter give 210 distinct masks in the normalized coordinates. For m≥7, enumerate every m-subset of those 210 masks and match its relation-code column multiset against the abstract catalogue. For m=9 and 10 none match. For m=7 and 8 only two classes each match:

| m | Normal representatives (coordinate forms 1,2,4,8,16,32 plus the entries shown) |
| --- | --- |
| 6 | no extra form |
| 7 | {48} or {56} |
| 8 | {14,48} or {7,56} |

For example, at m=8 the two compatible classes occur 82,320 and 10,290 times, counting support-and-subset occurrences in this normalization rather than inequivalent corrections. A separate subset maximization using the three-space cap, the one-line rule, and the four-space cap of six gives the same upper bound of eight.

Decode [the replay bundle](w13-rank-six-normal-matroids-1512.tar.gz.b64), unpack and run `bash replay.sh` with C++20. It reconstructs all original correction supports, the relation-code classes and the exact matches.
