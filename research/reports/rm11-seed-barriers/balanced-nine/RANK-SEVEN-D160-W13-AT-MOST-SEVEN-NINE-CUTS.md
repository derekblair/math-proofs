# Rank seven has at most seven nine-site normals

At the remaining thirteen-correction endpoint in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), original correction rank seven allows at most **seven** nine-site directions, down from the previous bound of fifteen. This is a necessary condition, not a proof of the endpoint or Lean verification.

Enumerate the dimension-five even affine relation spaces for thirteen corrections by sorted systematic columns. On each relation presentation enumerate every subset H of correction normals with pair multiplicity at least three, as required by the [exact two-pair exclusion](RANK-EIGHT-D160-W13-NINE-THREE-PAIRS.md). Reject any five normals in a three-dimensional subspace and any two intersecting additive lines. The former condition follows from the spectral weight sum, and the latter from uniqueness of the deficient plane. The largest remaining subset has size eight.

The 8,700 size-seven and 795 size-eight occurrences all have rank four. Express each ordered occurrence in coordinates from the first independent subset found by elimination, then sort. This gives four distinct size-seven and one size-eight normalized support. They are sufficient representatives, not claimed inequivalent or realizable.

For any such H, let n_x be the number of spectral sites projecting to x in the dual of its four-dimensional span. The full spectral evaluation on that span has weight 18 on H and one of 10,12,14,16 on every other nonzero direction. The sum of the fifteen word weights must be divisible by eight and at most 216. Since the translated 27-point spectrum is nonpunctured and projective, its projected fiber sizes are integers from zero to sixteen, with the zero fiber at most fifteen. For each assignment of the weights, calculate those fiber sizes by exact Walsh inversion.

At size eight the total must be 216, so precisely one of the other seven weights is twelve and the rest are ten. None of those seven assignments yields valid fiber sizes. At size seven, 140 allocations survive the fiber constraints. Thus the current argument excludes eight and larger but does not exclude seven.

## Replay

Compile the included C++ source and run with relation dimension five. Pipe or save the resulting normal-form records to `w13-high-triple-matroid-5-1332.log` beside the Python script, then run `python3 rank-seven-high-normal-fibers-1332.py`. No public code dataset or optimization solver is used in this refinement.
