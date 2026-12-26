# The minimum directions of a 33-point extremizer span at least five dimensions

If a 33-point subset of the binary eight-dimensional space has minimum affine cut twelve, its minimum directions span a space of dimension at least five. Here a cut uses the smaller side of a nonconstant affine partition, with a direction counted once. This is an unsigned restriction in the rank-eight, weight-136, half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). It excludes all cases of a four-dimensional minimum span, not the whole 33-point branch or the open problem. The computational component is checked by standalone integer replay, not Lean.

## Exhaustion

We already have [at least six directions](RANK-EIGHT-D158-THIRTY-THREE-POINTS-SIX-MINIMUM-CUTS.md) and [span dimension at least four](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-FOUR-MINIMUM-DIRECTIONS.md). Suppose the span U has dimension four and there are a minimum directions. The [earlier exclusions](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-FOUR-AT-MOST-ELEVEN-MINIMUM-CUTS.md) and [later certificates](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-FOUR-AT-MOST-NINE-AND-DEGENERATE.md) then leave only a ∈ {6,7,8} and polar rank zero or two on U. For a=7 the zero restriction is impossible by the odd-count argument in the latter report; it applies to any odd a ≤ 15, since the lower bound 114+2n_0 exceeds 51+2a−16z. The nonzero restrictions that survive the earlier census have rank two, truth masks 60 (weight 4) and 1020 (weight 8); the latter can have at most seven minimum directions.

Generate the 826 quotient occupancy orbits exactly as in the [orthogonal projection replay](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-FOUR-ORTHOGONAL-PROJECTION.md). Each archived continuation takes that exact canonical output. Normalize the complement to annihilate the polar core, enumerate all quadratic row-type multiplicities, and bound each local inverse by its cell size and parity. Keep the entire labeled list after the complement gauge; the full quotient stabilizer need not preserve it. Every actual set must satisfy the global moment counts, each cell's Parseval identity and its inverse at the inner origin. These impose the same nonnegative-column system as in the earlier proofs.

- **a=8:** 65 profiles and 28,673 coarse moment states. In the Q|U=0 case the default local Walsh entries are −7 and 5, and the small replacements 1 and −3 change every inverse entry by at most 1/2. For a row with cross character b≠0, the inverse in cell b has default magnitude six; for b=0 it has magnitude seven or five, according to the bias. If cell b has occupancy n_b, at least twice the positive part of the gap between that magnitude and n_b replacements are needed. Sum this requirement over the row multiplicities and compare to 51+2a−16z. This reduces 25,142 zero-restriction states to 971. The 3,531 rank-two states are unchanged. **4,502** exact separators exclude the union.
- **a=7:** keep both allowed rank-two types. All **1,944** labeled moment states across 131 profiles are excluded by exact separators.
- **a=6:** sum the small entries in each local row (the number of values 1 or −3). The sum over all rows must be 51+2a−16z. For each allowed labeled multiplicity template, apply a lower and upper bound to this sum from the row-type minima and maxima. The remaining **4,743** states across 252 profiles are all excluded by exact separators.

The final 11,189 certificates are integer vectors, nonnegative on every allowed column and strictly negative on the prescribed target. Independent source replays regenerate the row bank and the state list, then check all dot products with an explicit overflow guard, without an optimizer. No actual set or signing has been inferred from passing a preliminary filter.

## Replay

Each archive uses the same pinned quotient census (the output of the earlier orthogonal projection replay). Concatenate its numbered Base64 parts, decode, verify the compressed SHA-256, unpack, then run `bash replay.sh` with C++20, Python 3 and NumPy.

| Minimum directions | Terminal and archive prefix | Compressed SHA-256 |
|---|---|---|
| 6 | [terminal](w136-m33-min12-rank4-a6-0812-terminal.log), `w136-m33-min12-rank4-a6-0812.tar.gz.b64.part*` | `b4d9250d26d76eea1b141b4aea55115420fb5d065fb27f27cd97d33c7833e7fe` |
| 7 | [terminal](w136-m33-min12-rank4-a7-0812-terminal.log), `w136-m33-min12-rank4-a7-0812.tar.gz.b64.part*` | `6ed9f437eec0b054efa517fbe2b64eaec6ab190304ff83031ff3d80d18496190` |
| 8 | [terminal](w136-m33-min12-rank4-a8-0807-terminal.log), `w136-m33-min12-rank4-a8-0807.tar.gz.b64.part*` | `44fd209e2ef58820f3eada7901702a7dcab899645d676938a2834d275232104c` |
