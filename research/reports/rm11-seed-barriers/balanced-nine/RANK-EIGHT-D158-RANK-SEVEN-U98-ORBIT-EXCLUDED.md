# The u98 signed short orbit is excluded

The u98 entry with spatial support mask
`00000000000000038000000100010117` and a single negative sign at
63 cannot occur in the 31-point, minimum-ten, rank-seven branch of
the balanced nine-variable nonlinearity-242 problem. This is the fourth
signed short orbit excluded, after
[u107](RANK-EIGHT-D158-RANK-SEVEN-U107-ORBIT-EXCLUDED.md),
[u104](RANK-EIGHT-D158-RANK-SEVEN-U104-ORBIT-EXCLUDED.md), and
[the first u92 orbit](RANK-EIGHT-D158-RANK-SEVEN-U92-ORBIT-EXCLUDED.md).
It neither excludes the other 23 signed short orbits nor solves the
conjecture.

## Projected targets and symmetry

Use spatial basis (6,10,1,2,16,32,64), with the first two directions
spanning L. The frequency targets are a size-nine principal target
H, two copies of a size-seven target J, and J translated by 2.
The signed integer Walsh sums modulo three give these sets directly,
as checked by `u98-coordinate-control.py`. Removing the translation in
the final channel changes the singleton sign-product constraint by
character 2. The principal channel must remain distinguished; only
its other three channels can be permuted after normalization.
The short's unsigned quotient transform A is derived from the list
(0,1,2,2,2,4,8,15,16,17), with repetitions retained.

The two-target symmetry uses frequency maps y↦My+b₀ on H and y↦My+b₁
on J. Choose them to preserve the two target sets, preserve |A| under M,
and satisfy `b₀+b₁+M(2)=2` with addition in F2^5.
In spatial coordinates, they induce the same dual linear change
on all four channels and multiply channel signs by the corresponding
characters. The product of the four changes is the character with label
b₀+3b₁=b₀+b₁. The stated condition makes the original singleton
product condition invariant. The quotient support sizes and unsigned
test are preserved. Together with translations, the 48 exact actions
allow a representative anchor mask to replace all equivalent masks.
For the proof only necessary quotient conditions are used; no candidate
passed the singleton signing test.

## Exact closure

Full affine rank seven requires at least six occupied spatial quotient
fibres. At q=6,7 there are no cost profiles. For q=8 through 21, the
profile counts are

`1, 1, 55, 130, 250, 302, 374, 344, 299, 190, 144, 77, 48, 7`.

These sum to 2,222. The budgets are computed from the local four-channel
support table and the complete inverse-weight lists for each target
through defect four. Higher costs are conservatively admitted using
the support congruence. A channel with target cardinality t,
spatial inverse weight w and defect d satisfies d≡2w−t (mod 3).
This formula, including the general unnormalized integer Walsh
Parseval identity behind it, is now kernel-checked in
`RankSevenWalshDefectCongruence.lean`. The attached Lean 4.34.1 compiler
record uses `--trust=0 -DwarningAsError=true` and only standard axioms.

The recorded joins cover all 2,222 declared profiles. They enumerate
the exceptional fibre assignments within the projected support
dictionaries, enforce the unsigned quotient coefficient bound, and
derive the last phase on every singleton. There are 70,711 exact
final-phase trials and zero singleton-compatible signings. The
symmetry is used only where marked in the recorded rows. Earlier
unreduced passes are retained where they completed first. A separate
q=20 check confirms the difficult pair constraints: the two weight-19
cost-one projected masks have unique phases, H and J+2 are disjoint,
and the last exceptional support combination has no spatial match.

Run `bash replay-u98-orbit.sh verify` to regenerate the controls and
check every recorded profile key and total. `full` mode reruns the
generic solver on the profiles, using symmetry representatives.
The text ledgers contain the exact parameters, solver, channel order,
topology count, layout, pair, triple, phase and outcome counts for
each recorded scope. The algebraic lemmas are checked in Lean; the
orbit-level enumerations and overall conjecture are not.
