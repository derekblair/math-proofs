# Deviation twelve: one and two flips are excluded

This is part of the rank-six weight-144 profile in the balanced
nine-variable nonlinearity-242 question. Alongside the
[high-flip report](RANK-SIX-WEIGHT144-DEVIATION12-HIGH-FLIPS.md),
it leaves only zero flips at deviation twelve. It is an exact
computational replay with written reductions, not Lean
verification and not a solution of the whole profile.

## Scalar frontiers

The complete necessary frontier for one or two flips is:

| Flips | Affine dimension | Compulsory directions | Low count |
|---:|---:|---:|---|
| 1 | 5 | 20 | 20, 24 |
| 2 | 4 | 16 | 16, 20, 24 |
| 2 | 4 | 28 | 28, 32 |
| 2 | 5 | 22 | 24, 28 |
| 2 | 5 | 28 | 28 |

The support-shape generator starts with an affine basis and
adds one point at a time up to the required size, reducing
by an exact affine-isomorphism test at each step. This is
exhaustive: every larger spanning support has a spanning
subset obtained by deleting a nonbasis point, and an
affine isomorphism of that smaller support carries the
extra point into the next augmentation list.

For the scalar test, an affine sign character makes every
deletion sign on the deletion support's affine basis positive.
Multiplication by this character translates the unsigned U
root spectrum in dual coordinates. The active quadratic masks
are already enumerated at all 64 translates, so the cost
prefilter can run once per relative translation between the
root spectrum and active mask. After passing it, all joint
translations are reinstated when the low-count dynamic program
uses the fixed normalized V mean profile. This reduction
preserves the prior scalar test; in a direct cross-check the
old and new scanners returned byte-identical ordered mean
banks for six deviation-ten inputs and the zero- and one-flip
rank-six inputs at deviation twelve.

## Exclusions

When a pure exterior hyperplane exists, its three rows need
at least six exterior tags. This excludes the two-flip
dimension-four budgets with surplus four and dimension-five
budget with surplus two.

The two-flip dimension-four 24-low case has surplus eight,
so at least one row has at most two tags. Both must belong
to the pure hyperplane. Exact affine compression of the
marked mean profiles leaves eight cases, and the signed
small-row atlas finds no admissible row.

For all remaining cases in the table the signed V atlas
and exact triple join exclude every candidate orbit. They
use the exact local low budgets, including zero and one
low where applicable, and impose the exact occupied
weight 114 - m/2 - 2w. The dimension-four tight budgets
give three mean orbits each. At one flip and 20 lows there
are three orbits; at one flip and 24 lows only one. At
two flips and 28 lows there is one rank-five orbit for
each compulsory support size. In particular, the rank-five
case with 22 compulsory directions produces 20,736
individual magnitude rows on an aligned representative,
with 9,259,008 weight-and-pure-mask compatible triples
examined before imposing the remaining costs, and none passes.

## Replay

Run **python3 rank-six-144-t12-low-flips.py**.
It builds the exact signed row and affine color helpers,
and **rank-six-144-gram-shift-fast.cpp** for the scalar check.
