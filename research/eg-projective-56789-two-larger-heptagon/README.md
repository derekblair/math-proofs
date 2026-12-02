# Projective 5–9: two larger neighbors allowed if one is a heptagon

[Written proof and finite controls](CHECKPOINT.md). For a polyhedrally embedded cubic projective-plane core with faces of length 5–9, replace any subset of vertices by triangles. A simple 8-, 16-, or 32-cycle is guaranteed if each nonagon either has at most one neighbor of size at least seven, or has exactly two and at least one is a heptagon. The other larger neighbor may be an octagon or a nonagon. The condition is per nonagon, so mixtures are allowed. No other face-adjacency, marking, or width restrictions apply.

The finite patch stages also exclude P4, P5, H3, and B2 in the broader class with at most two larger neighbors per nonagon, regardless of their sizes. The still-open two-neighbor case can therefore be reduced to configurations involving a nonagon touching two faces of size 8 or 9. This is not the unrestricted 5–9 result or a Lean proof.

The [one-larger-neighbor theorem](https://github.com/derekblair/math-proofs/tree/678d7b28458842caa94f393583f1be7930f5a875/research/eg-projective-56789-one-larger-neighbor/) and its earlier pinned prerequisites supply the stated transfers. After verifying the manifest, run `bash check.sh` and compare to REPLAY.log. No priority claim is made.
