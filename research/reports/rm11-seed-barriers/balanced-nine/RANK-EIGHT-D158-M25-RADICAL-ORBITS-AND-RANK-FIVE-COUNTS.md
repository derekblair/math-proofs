# Radical symmetry and two more rank-five correction counts

In the 25-point signed eight-cut reduction, rank-five class 0
cannot have 12 corrections, and rank-five class 2 cannot have 14.
These exclusions concern correction counts, not whole classes.
Ten of eighteen classes remain fully excluded. This is written
reasoning and exact external replay, not a Lean certificate or a
solution of Open Problem 1.

## Quotient the radical slots

The exact centered linear stabilizer acts on the tangent radical
z while preserving the active bit. Compute it by choosing a
basis from the eight nonzero-modulo-three frequencies and testing
every compatible image of that basis on the whole Walsh array.
For a radical outside the short tangent hull, use a linear map on
the complementary coordinates and a shear into the tangent
space to move it to the first complement coordinate. Such a map
fixes the centered Walsh array. Translation in the corresponding
spatial complement then sets the active bit to zero, preserving
the same centered array. These transformations preserve the
correction totals and the phase, signed-pin and capacity
conditions. The representative of every emitted slot is checked
to be in the same input bank.

The 92,134 paired-moment slots in the eight remaining classes
reduce to 5,970 representatives. The bounded five-moment sumset
pass on the 652 representatives whose scope has at most 40
representatives gives 201 exclusions, 123 reachable moment sums,
and 328 unresolved at the state limit. This pass alone is not
the physical search.

## Rank-five correction counts

- **Class 0, count 12.** The only two representatives have
  q equal to 2 or 3, active count 2, and transverse radical 32.
  The projected fibre program permits one active transform in
  each case and no inactive transform. This excludes both quotas
  without needing any physical lift.
- **Class 2, count 14.** The three remaining quotas give 16
  radical representatives. Eight fail joint moments. Across the
  other eight, exact projected fibre menus and the omitted zero
  pairs jointly leave seven physical seeds. For the interior
  seed, six ordinary one-site fibres have linearly independent
  affine evaluations on the short tangent space. A transverse
  affine shear can set the lift at all six to zero
  simultaneously without changing their lower coordinates, signs
  or phase half. Exhaustive physical reconstruction with this
  normalization tests 1,327,104 lifts across the seven seeds.
  Of these, 34,560 satisfy the scalar palette and none has
  quadratic phase of rank six. No opposite-side test is needed.

The projected fibre recursion uses exact suffix bitsets indexed
by remaining total, remaining zero-centered count and Walsh
coordinate. It removes a prefix only if some tangent menu is
unreachable. Positive controls match the previous direct
rank-five joins.

The replay archive [part 0](m25-radical-orbits-replay-part-00)
and [part 1](m25-radical-orbits-replay-part-01) concatenate and
base64-decode to gzip SHA-256
`33569edf7722b37a60e2499d686732f056f538a670622feccb666ff5c6ffe765`.
It includes the sources, inputs, terminal records and a separate
coverage checker. Regenerate the slot input using the prior
moment archive and M25PairedSlots.py with M25_SLOTS=1. Build the
physical and projected C++ checks with C++20 and `-O3 -mpopcnt`.
