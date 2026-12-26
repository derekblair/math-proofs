# The remaining lower correction ranks have at most eleven nine-site cuts

For the thirteen-correction half-distance-160 endpoint in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), original correction rank five has at most **eleven** nine-site directions, and rank six has at most **ten**. The previous bounds were fifteen for both ranks. In each rank the possible counts are now narrowed to 1, 2 and the integers from 6 up to the indicated cap. The exclusions are exact computer-assisted deductions, not yet verified in Lean and not a solution of the endpoint.

## Rank six: bound the set of triply repeated differences

Normalize a basis of the 13 correction points to 0 and the six coordinate points. Enumerate the six remaining points among the other 57. Every correction configuration is covered up to affine coordinates; distinct enumerated supports need not be inequivalent. There are 36,288,252 normalized presentations.

For each, count pair differences exactly. Every nine-site normal is a difference of multiplicity at least three by the [local two-pair exclusion](RANK-EIGHT-D160-W13-NINE-THREE-PAIRS.md). If the span of the nine-normal set has dimension at most four, the [four-dimensional result](D160-W13-FOUR-DIMENSIONAL-NINE-NORMALS.md) already bounds its size by two.

Among the 3,345,881 distinct triple-support masks of span at least five, find the largest possible subset of span at least five meeting every three-space in at most four elements. Whenever a three-space intersection has size above four, restrict that intersection to every possible four-subset, and recurse. This covers any admissible subset: each intersects the selected space in at most four points and can be extended there to a four-subset. A branch whose entire span is below five cannot qualify. The maximum over all roots is ten (134,365 examined roots, with remaining roots pruned by cardinality; 254,710 recursive calls). This is not a claim of a realizable endpoint with ten cuts.

## Rank five: compress the high-weight coset

A rank-five set of twelve or more high directions spans five, since the bound in a four-space is eight. Across all 31 nonzero directions of its span, five high directions cannot occur in a three-space and at most fifteen high directions can occur in all, by the pointwise weight-sum inequality. Fix five independent high directions as the coordinate forms and enumerate the other high directions subject to the three-space condition.

For sizes 12, 13, 14 and 15, the exact normal inventory contains 330, 165, 55 and 11 normalized supports, respectively. Each is contained in the odd-weight coset of the linear forms (the coordinate forms all have odd weight). Let z=31 denote their common odd functional in the projected point space. Write nₓ for the number of spectral points projecting to x in the five-dimensional quotient. On each pair {x,x+z}, compute the signed fiber difference Dₓ=nₓ−nₓ₊𝓏 by inversion of the sixteen odd forms alone. The high forms have Walsh value −9; the at most four other odd forms have values in {−5,−1,3,7}. Exact inversion and parity leave 2,840, 660, 110 and 11 distinct difference vectors in the four cases.

Every compatible fiber-pair total is of the form |Dₓ|+2tₓ, with integer tₓ≥0. The individual fiber sizes must be at most eight (only three residual coordinates), which gives tₓ≤8−|Dₓ|. The pair totals sum to 27. Enumerate all these bounded allocations and demand that each of the fifteen nonzero even forms has weight in {10,12,14,16}, since all high directions are odd. No allocation survives for any of the four sizes. Size eleven has 5,740 surviving projected fiber vectors at this stage and is not counted excluded.

Decode [the gzip replay bundle](w13-low-rank-nine-caps-1442.tar.gz.b64), unpack and run `bash replay.sh` with C++20. It regenerates the rank-six triple supports and maximal subsets, and both rank-five coset calculations. The rank-five restriction is spectral and does not depend on the correction-set census.
