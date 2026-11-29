# Exact odd-square, complementary, and prescribed-star families

Read FAMILY.md for two new exact dimensional families extending Wang v1's stated list, including the checked compact constructions in dimensions 51, 63, 67 and 79. Read STAR-FAMILY.md for the max-preserving center-hole reduction in even total dimension and the further odd-dimensional full-star families. These results do not determine the unrestricted square-free extremal number or its asymptotic density.

All data in this archive are source-derived and replayable offline using Python 3 and Lean 4.27.0 (Std only; no Mathlib). Run LEAN=/path/to/lean bash replay.sh. Both 63/67 weighted base profiles and the 4-bit local lifting identity are Lean kernel controls with propext only. The 51/79 script directly verifies all 65,536 vertices of each weighted base; the huge unweighted graphs follow by the precise mathematical lifting proof, not by exhaustive enumeration or a Lean proof of the entire family.

Optional symbolic check: with the pinned built Mathlib at commit
a3a10db0e9d66acbebf76c5e6a135066525ac900, check
`HammingHeavySeed.lean`. This proves the general two-layer affine
integer operator eigenvector identity and the exact squared-norm
change for a ±1 weight perturbation. It takes the Hamming-code
neighbor and squared-adjacency identities as premises; it does not
formalize the existence of the Hamming codes or Wang's lifting.
