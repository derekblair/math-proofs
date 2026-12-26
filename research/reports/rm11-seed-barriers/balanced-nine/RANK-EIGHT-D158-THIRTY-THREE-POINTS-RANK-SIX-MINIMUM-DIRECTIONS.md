# Exact fiber obstruction for the five-dimensional minimum-direction span

This excludes the case in which the minimum directions of a 33-point subset of the binary eight-dimensional space, with minimum affine cut twelve, span exactly five dimensions. Together with the [previous exclusions](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-FIVE-MINIMUM-DIRECTIONS.md), the minimum directions have span dimension at least six. This is an unsigned restriction in one branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). The original problem and the larger minimum spans are not settled here, and this is not a Lean verification.

## Labeled quadratic types on the seven exterior rows

Use the [exact rank-five quotient intake](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-FIVE-PROJECTION-INTAKE.md) to generate the five-dimensional occupancy n (each cell has size 0 through 8). Write U for the minimum span, and choose a three-dimensional complement polar-orthogonal to the nondegenerate part of the normalized half-weight quadratic on U. Let t index its seven nonzero frequencies. The row's digit restriction has cross character b(t) and bias c(t). The map b is linear with image in the annihilator of the nondegenerate core, and c is an anchored quadratic on the three-space. Enumerate every possible cross-image subspace of dimension at most three; for each, fix the images of the first basis vectors to be a basis of that subspace and the remaining images to be zero. This loses no generality by a linear coordinate change in the three-space. Enumerate all 64 anchored quadratics in those coordinates. This supplies the full labeled digit template, not just its row multiplicities. Compute the ambient quadratic weight g from it and use the [global moment restrictions](RANK-EIGHT-D158-THIRTY-THREE-POINTS-SIX-MINIMUM-CUTS.md) to determine the four non-minimum Walsh counts.

## Exact local optimization

For each exterior row t and projected cell x, let D_x(t) be the normalized inverse of the default Walsh row (−7 or 5, based on its digit), and let X_x(t) be the actual inverse. If the fiber at x is the subset F_x of the three-cube, then X_x(t)=Σ_{v∈F_x} χ_t(v). Let d_x(t)=2D_x(t). A small Walsh entry (1 or −3) differs from default by eight. Inverse Walsh Parseval gives, summing over the exterior rows:

    Σ_x Σ_{t≠0} (2X_x(t)−d_x(t))² = 8 · (number of exterior small entries).

The exact exterior small-entry target is the global count 51+2a−16z minus the small entries already present inside U. Here a is the number of minima and z is the origin flag. This also supplies a separate per-row necessary bound based on the distance from d_x(t) to the permitted values of 2X_x(t).

For the sum in a single cell, expand the square. Its first term is exactly 4n_x(8−n_x) by Parseval on the fiber, and Σ_{t≠0}d_x(t)² is fixed by the template. The cross term is

    −4 Σ_{v∈F_x} L_x(v),   where L_x(v)=Σ_{t≠0}d_x(t)χ_t(v).

Thus the exact minimum over fibers of size n_x comes from taking the n_x largest of eight integer scores. For the origin cell, force the zero point in or out according to z before picking the rest. Sum these per-cell minima to get a lower bound for the actual total. Even though global compatibility restricts which fiber choices can coexist, relaxing their choices independently is safe for this lower bound.

## Replay and scope

The solver considers the same 3,072 four-coordinate chart representatives and the same 57,943,306 labeled occupancy joins as the intake. For each it tests all allowed quadratic templates and origin flags against the global moments and the exact fiber lower bound. No optimizer, floating point, or unchecked solver status is used. The replay also verifies the score-order formula against full 256-subset search at sampled template/cell pairs.

All 51 terminal shards cover exactly 3,072 chart representatives. They test 493,361,066 residue pairs, including 57,943,306 valid occupancy joins. **No candidate survives.** The run also checks 1,847,296 direct subsets as controls of the exact per-fiber bound. The [terminal audit](w136-m33-min12-rank5-fiber-0826-terminal.log) and [source replay](w136-m33-min12-rank5-fiber-0826.tar.gz.b64) are included. Decode, verify compressed SHA-256 `ad5a15fbb43389c7629fe6a781e583e849ab837988c957df1abc6d7189cae028`, unpack, and run `bash replay-fiber.sh` with C++20 and Python 3. A [second complete source-only run](w136-m33-min12-rank5-fiber-0826-fresh.log) regenerated the canonical input and reproduced all 51 shard transcripts byte for byte.
