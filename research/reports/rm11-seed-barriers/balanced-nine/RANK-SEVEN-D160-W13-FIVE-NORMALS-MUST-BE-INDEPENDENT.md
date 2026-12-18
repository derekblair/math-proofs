# If rank seven has five nine-site normals, they are independent

In the thirteen-correction half-distance-160 endpoint of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), original correction rank seven has at most five nine-site normals by the [previous exclusion](RANK-SEVEN-D160-W13-AT-MOST-FIVE-NINE-CUTS.md). If equality holds, the five normals must be linearly independent. The rank-five branch and the branches with four or fewer normals are not excluded here. This is a computer-assisted restriction, not yet verified in Lean.

The same exact sorted systematic correction-relation census yields twelve normalized five-normal supports: eleven of dimension four and the independent set of dimension five. The admissibility prefilters are unchanged: every normal comes from a correction direction of multiplicity at least three, no five normals fit in a three-space, and two additive lines cannot intersect.

For each of the eleven rank-four supports, invert the quotient's Walsh transform as in the six-normal proof. The five designated evaluations have weight 18, the other ten nonzero evaluations in their span have weights in {10,12,14,16}. Across 1,441,792 weight assignments surviving the total-sum test, 18,950 integral fiber vectors survive. Grouping by the full linear group of the four-dimensional quotient gives 295 orbits.

Every residual nonzero character has all sixteen extended evaluations outside the span of the five candidates, so its signed row has the established {-5,-1,3,7} palette. The exact row inventory gives 1,020,584 signed row occurrences before deduplication and the row-energy filter. Run the simultaneous per-fiber Fourier-square prefix test, then test each surviving assignment by assigning actual fiber subsets under the full signed row tables. Twenty orbits pass the square test. None passes the signed test. The final large orbit is split by the index of the first square row modulo four; each class is separately exhausted and the four classes are disjoint and exhaustive. This uses the same mathematical conditions as the six-normal proof, with no published code census or numerical optimizer introduced here.

## Replay

Decode [the adjacent base64 gzip bundle](w13-rank7-five-span4-excluded-1412.tar.gz.b64), unpack, and run `bash replay.sh` with C++20 and Python 3. The replay regenerates the two support counts, all 295 quotient orbits, the square survivors and the final signed exclusions.

An additional count on the independent five-normal fixtures finds 2,952 occurrences in the systematic census, all with exactly 20 correction directions of multiplicity at least two. These are occurrences in the census, not inequivalent configurations or actual endpoint candidates. An independent integer Walsh inversion in C++ reproduced the entire ordered list of 18,950 rank-four fiber vectors from the Python replay.
