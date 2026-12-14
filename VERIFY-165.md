# PR #165 verification

**PARTIAL.** The computer-assisted argument supports the stated exclusion. A second computation using different geometric constraints also gives zero survivors. Lean proves the geometric lemmas and rejects the supplied residual tables. There are two open inputs to the Lean exclusion.

1. `TomarPencil.Complete A` must put every nonconcentrated geometric pencil into the tables. This includes the grid reduction, quotient completeness, necessity of the graph tests for the normalized charts, exhaustive generation of all singleton covers and assignment of common bit positions to actual lines. The accompanying Python search and paper address this mathematically. Lean checks the final disjointness decisions on concrete lists. It does not derive the lists from the geometry.
2. `A.LineCap` must hold for the arc from a subplane and its free points. This is the line bound in [Tomar, Theorem A](https://hexagonmath.org/pdf/2611.00389v1). Section 7 uses classification and a SAT exclusion. I checked the statement and its applicability, without re-proving or replaying that separate classification.

The scoped zero-block-free exclusion needs the first input. The actual-plane corollary uses both. No counterexample emerged. Neither result excludes other profiles or proves nonexistence of an order-twelve plane.

## Source and scope

I inspected draft [#165](https://github.com/derekblair/math-proofs/pull/165) at `959959338c9af36b71de1af2c2f4785b60613167` and incorporated master `9a576cbcf7cecf471158dbcfb8d35a0f90969c01` into its branch in `22171c78bd57051b17e13b8ea0e814e8acb66c4f`. The [original proof](research/tomar-all-pencil-exclusion/PROOF.md) distinguishes the computational zero-block-free assertion from the corollary about an actual plane. The [new paper](preprints/tomar-pencil/paper.tex) makes the same distinction.

I treated the fetched research scripts as data. I did not run or compile them, use their replay commands or run fetched Git hooks. The independent search is new code. The [reproduction instructions](preprints/tomar-pencil/) use just the Python standard library for the finite search.

## First-hand checks

I reconstructed the admissible masks and the grid action. The symmetry group on the zeros has order 1,296. An ordered grid is normalized under independent row and column permutations. There are four compatible plane lifts per zero stabilizer element, given by even flips of the three grids after packet permutation.

| Zero stabilizer | Packet orbits | Chart orbits | Original evidence checked |
|---|---:|---:|---|
| 1 | 223,510 | 3,095,136 | 3,025 consecutive manifest intervals |
| 2 | 2,847 | 62,643 | 123 consecutive manifest intervals |
| 3 | 101 | 2,486 | 101 projected and concrete packet keys |
| 4 | 170 | 12,435 | 25 consecutive manifest intervals |
| ≥6 | 66 | 5,100 | 21 projected, 38 small concrete, 7 large concrete |
| Total | 226,694 | 3,177,800 | No uncovered interval or missing packet key |

For strata 1, 2 and 4 I independently generated the rank streams, matched the SHA-256 of each interval to the archived receipt, checked the start and completion keys, source pins, interval joins and accounting identities, and matched the receipt digests. The SHA-256 values of the full reconstructed streams, in that order, were

```text
7bf4bb71c4701b8f8237a092ef27a15c38c4160c2b4216f702cbdc6b193dc5b5
d238336d9262c17f8f7311c98d4a1127f4cdbbbaf31d6b510eca2e5a293683ed
a04896f678f95f33084c00678c9bb6796decf2131df108b5f432844b03938aed
```

For the other strata I matched packet keys, literal and orbit counts, projection flags, exclusion totals and the available transcript pins. These checks establish the extent and internal consistency of the records. The original geometry engine was not replayed.

## Independent exclusion

The independent computation uses the outside meeting point of each pair of disjoint secants. An endpoint count and an even dot product leave 4,943 packet orbits and 236,444 charts. Proper four-colorings of within-packet disjointness graphs with prescribed local counts leave 50 packet orbits and 322 charts. Each singleton radial requires an exact cover of 27 grid cells and 27 residual slots. The minimum number of incompatible directions is one for 32 charts, two for 285 charts, and three for five charts. Thus all 322 fail, without enumerating affine singleton labels or internal completions.

I regenerated the complete [Lean catalog](lean/MathProofs/TomarPencil/Catalog.lean) byte for byte with Python 3.14.4. Its SHA-256 is `6e630d49caa682997abe7ca55fdf33a16564d3b718c46c6e0980fd6c16bda8b9`. A fully concentrated positive control outside the search has four disjoint projection masks with actual covering rows.

## Formal boundary

The [Lean map](lean/docs/tomar-pencil.md) lists each lemma and its assumptions. `TomarPencil.residual_exclusion` and `TomarPencil.Pencil.concentration_forces_third` are unconditional implications about the supplied tables and the concentrated configuration, respectively. The final statement is `TomarPencil.exclude_pencil (cover : Complete A) (cap : A.LineCap) : IsEmpty (Pencil A)`. Neither hypothesis is silently postulated.
