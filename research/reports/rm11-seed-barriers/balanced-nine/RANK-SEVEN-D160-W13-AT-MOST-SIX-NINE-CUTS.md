# Rank seven has at most six nine-site normals

For the thirteen-correction half-distance-160 endpoint of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), original correction rank seven allows at most **six** nine-site normals. The previous [normal geometry and fiber inversion](RANK-SEVEN-D160-W13-AT-MOST-SEVEN-NINE-CUTS.md) already reduce the seven-normal case to 140 possible spectral fiber-size vectors. All 140 are inconsistent with simultaneous Fourier evaluations. This is an exact computer-assisted exclusion, not yet checked in Lean; six and smaller are not ruled out.

## Simultaneous fiber constraints

Use the eight-dimensional translated spectral coordinates of the prior reduction. Let the four-dimensional span of the seven weight-18 forms be U. Split the ambient point coordinates as (x,t), with x in the dual of U and t in a four-dimensional binary space. Write S_x for the distinct points t in fiber x and n_x for its size. For each nonzero residual character e set

```
a_x(e) = sum_{t in S_x} (-1)^(e dot t).
```

For every e there are 16 extensions by forms in U, and none belongs to U. By the seven-normal hypothesis their weights are in {10,12,14,16}. Equivalently the transform of the integer tuple a_x(e) in x lies in {-5,-1,3,7}. Each component takes values -n_x,-n_x+2,...,n_x. Enumerate those tuples exactly; keep their component squares. Parseval requires the sum of the fifteen squared entries for column x to be 16 n_x - n_x^2, since a_x(0)=n_x. Also drop rows whose total energy plus fourteen times the maximum eligible row energy falls below the sum of these column targets.

If n_x=2, the locations e with square 4, including zero, are exactly the annihilator of the nonzero difference between the two points. This is a hyperplane in the character space. Its indicator at b+c is 1 exactly when the indicators at b and c agree. If n_x=3, square 9 means the character agrees on all three points; the two independent differences cut out a codimension-two subspace. Exactly two of b,c,b+c cannot be in that subspace. The required nonzero occupancy counts are seven and three, respectively. These implications are purely necessary; no realizability claim is made for any row.

Assign the admissible square rows to characters 1 through 15 in binary-coordinate order. Check both implications for each completed additive triple and bounds on the remaining square energy and maximal-square counts. There is no loss in choosing the lexicographically smallest assigned row among vectors outside the span of the previous basis vectors, first for 1, then 2, 4 and 8. Every genuine assignment admits such a basis. This permits enforcing a nondecreasing order on basis rows and requiring every row in the new span coset to be at least its basis row. The numeric ordering is only a search symmetry; all row equalities are allowed.

The exhaustive basic replay visits 72,109,364 search nodes and rejects all 140 allocations. A second replay also enumerates literal subsets of the 16 points of the largest fiber, using the resulting allowable Fourier-square prefixes and the total-energy deficit to prune. It reaches the same result. The basic replay passes 240 positive controls built from actual binary subsets.

## Replay

Decode [the adjacent base64 gzip bundle](w13-rank7-seven-normals-excluded-1352.tar.gz.b64), unpack it and run `bash replay.sh`. It rebuilds the upstream 140 fiber allocations, enumerates the 487,872 signed row occurrences before square deduplication and energy filtering, and runs both checks with standard C++20 and Python. No optimizer or external code census is used in this refinement. The separate no-nine and punctured exclusions retain their previously documented dependencies.
