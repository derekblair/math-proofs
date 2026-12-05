# Odd image-nine, actual two-bridge graph

`FullOddImageNine.lean` kernel checks the full actual two-bridge endpoint, with no displacement-profile exclusions. Assumptions are recorded directly in its theorem signature. This is not an unrestricted graph theorem: the affine and derived-transitivity premises are explicit.

Files in this addendum overlay the existing image-nine formalization and earlier full-slits sources. Compile the older modules (ReachableSquare, PointwiseAffine, SlitGeometry, FullSlits), then TwoCommuting, SlitCycleConversion, and FullOddImageNine. They import the checked AtlasImageNineUnequal endpoint and its existing dependencies. Logs are from ordinary Lean 4.27.0 with Mathlib commit a3a10db0e9d66acbebf76c5e6a135066525ac900. No native oracle or sorry axiom.

Replay from the repository checkout with
`bash replay.sh /path/to/the/built/pinned/mathlib4`, Lean 4.27.0 on
PATH. It first builds the adjacent verified chart package and then
compiles the eight two-bridge modules above. A fixed `BUILD_DIR`
allows the underlying arithmetic and chart compilation to resume.
