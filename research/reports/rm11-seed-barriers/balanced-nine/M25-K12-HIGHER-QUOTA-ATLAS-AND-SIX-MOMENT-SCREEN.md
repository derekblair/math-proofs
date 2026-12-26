# Higher zero quotas: exact atlases, and a necessary screen at quota six

This advances the rank-six class-zero count-twelve chart. Quotas zero,
one and two were already excluded. The higher quotas remain open;
the calculations below are external, not a Lean certificate.

A signed zero support is a three-colouring of the 46 zero sites, with
exactly q nonzero labels. Independent Burnside counting over the
144 centered-base maps and 128 affine layer shears uses the
polynomial `∏(1+2t^ℓ)` on permutation cycle lengths ℓ. Direct group
expansion independently checks the full q=3 and q=4 atlases. For
q=5 and q=6, extend the earlier atlas representatives by an arbitrary
new signed site and normalize the resulting support; this covers
every orbit by deleting a site first. The greedy shear normalization
uses a seven-bit linear basis and a fixed order of quotient coordinates.
The number of distinct normalized keys matches the independent
Burnside count in both cases.

| q | Labelled signed supports | Signed orbits |
|---|---:|---:|
| 3 | 121,440 | 410 |
| 4 | 2,610,960 | 3,056 |
| 5 | 43,864,128 | 22,752 |
| 6 | 599,476,416 | 167,727 |

## Quota-six direction and moments

If p of the six nonzero-base corrections are active, the capacity
test is `Zinactive − (6−p) ≥ 30`. Only four oriented radical choices
have `Zinactive ≥ 30`. For any one choice, partition the 128
frequencies into pairs `y,y⊕z`. Let `c,d` be the movable correction
contributions from the active and inactive halves at y, `e=±1`
be the active character, and `s` be the allowed palette sign at y.
The paired sign is necessarily `e·s`. The known contribution of
the fixed active zero sites at y is `Z_a`, and their count is `q_a`.
Let `A_0=(A_y+eA_{y⊕z})/2` and `A_1=(A_y−eA_{y⊕z})/2`.

For every pair, enumerate all `c,d` in their true sign-count ranges and
check both signed palettes. A valid chart must have the following
sum over pair representatives:
```text
Σ (c², d², s·c, s·Z_a, A_0·c, A_1·d)
  = (64p, 64(6−p), 8p, 8q_a, 64p, 64(6−p)).
```
The squared and cross terms are Parseval on each half. The two
sign terms follow from the magnitude-16 Walsh phase on active sites
and required sign agreement at those sites. The sign test treats
each coordinate independently, so survival is only a relaxation.

Coordinate emptiness rejects 2,611,710 of 2,683,632 modes.
Separate exact moment intervals reject another 29,263.
A memoized finite sum search rejects another 3,057 modes; it
subtracts a permissible six-vector per frequency pair, uses
suffix interval bounds, and returns unknown on reaching the
4,000-state cap. All 34,381 capped modes are retained.

Exactly 39,602 modes in 28,852 charts remain after these tests.
Thus 138,875 of 167,727 signed quota-six orbits are excluded by
these necessary conditions, but the other 28,852 still require
full signed-support and opposite-side checks. The direction/moment
screen retained all 28,521 independently checked quota-two pins
in a differential comparison.

## Replay and reusable rank table

Recover the previous centered-base and linear-map inputs. Strip
the file prefixes and compile the C++ sources with C++20. Run
the linear-generator and Burnside scripts on the 144-map list.
Generate q=3,4 using `K12SignedZeroAtlas` with the base and generated
linear generators; use `AuditK12ZeroAtlas` with the base, all
144 maps, and each atlas to re-expand them independently.
Generate q=5,6 using `K12AugmentZeroAtlas` with the base, all 144
maps, and the preceding atlas. The checksums pin the exact outputs.
Then run the directional solver without DP for mode intervals,
and `bash run-k12-q6-moment-dp.sh` for all 41 exact capped-DP shards.

The table builder independently checks every one of the 2,097,152
seven-by-seven alternating matrices. For each nonzero candidate
radical vector it enumerates its 32,768 compatible matrices using
the 15 free non-pivot edges. This gives 4,161,536 incidences and
1,763,776 matrices with a unique nonzero radical. The table includes
the radical and its quadratic value. The cached and independently
rebuilt table variants have byte-identical outputs on q=3 cases
3, 11 and 31; the cache is a computational improvement, not a
claim about asymptotically fastest algorithms.
