# Rank seven: the u104 short orbit is excluded

The u104 signed short orbit cannot occur in the 31-point, minimum-ten
branch of the balanced nine-variable nonlinearity-242 problem. This
excludes the second of 27 signed short orbits, alongside
[u107](RANK-EIGHT-D158-RANK-SEVEN-U107-ORBIT-EXCLUDED.md).
It does not exclude the other 25 or solve the conjecture.

The [earlier projection limit](RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SEVEN-PROJECTION-AT-MOST-EIGHTEEN.md)
already excludes 19 or more occupied fibres and clean slices. The
[eighteen-fibre reduction](RANK-EIGHT-D158-RANK-SEVEN-U104-EIGHTEEN-FIBRES-EXCLUDED.md)
details the spatial Walsh coordinates, defect budget, and sign test.
It was independently replayed at all 36 cost profiles, with 326,400
phase trials and no compatible signing.

For smaller projections, the same proof starts with q singleton fibres
and allocates a budget of 21-q additional sites. The profile generator
tracks the number of exceptional fibres and the deficits of the four
channel weights relative to q. At each step the possible channel masks on an
exceptional fibre come from the order-four local Walsh transform, independently
enumerated for 81 ternary inputs. A physical double gives two active
channels; a triple gives three; a physical quartet gives one or four.
For the arithmetic profile generation the channel labels may be freely
permuted: all frequency targets are J after an optional modulation, and
the location of that modulation does not change the core product test.
The integer inverse size w imposes defect congruence d≡2w modulo three.
All excluded low defects are directly checked through cost four. The
opposite half has rank seven, so its projection along the two-dimensional
space L has rank five and occupies at least six fibres.

The profile counts for q=18,17,16,15,14,13,12 are respectively
36,55,37,23,11,8,1; at q=11 down to six no cost profile survives.
For each of the 171 listed profiles, the solver enumerates the labelled
exceptional fibre locations with fixed spatial inverse supports for
one or two channels. The remaining labels in the anchor are the
common singleton fibres. It rejects Walsh quotient coefficients that
violate the original unsigned limit and enforces the required product
of all four ternary signs on each singleton. It enumerates the residual
phases on exceptional sites, not just supports. All 336,896 phase trials
fail before the need for any additional physical test.

Two high-volume cases use the two-mask membership join. The q=17
all-weight-15 case uses the same dictionaries with the join grouped by
both masks. At q=16, inverse weights (15,15,12,12) and defects all three,
the two weight-12 masks come first. This is only a change to visit order.
The two listings have no unsigned-eligible sign trials.

Run `bash replay-rank7-u104-orbit.sh`. The complete first pass is in
`rank7-u104-recorded-171-scopes.log`; profile keys and totals are verified
from fresh histogram and enumeration output by the replay script.
`RankSevenU107TenFibre.lean` kernel-checks the shared local fibre weight
and singleton-sign facts, plus the final u107 quotient argument.
The reported full-orbit counts come from the recorded pass; the fresh replay of q=18 also completed. The full spectrum, profile and join calculations remain external exact
computation, not end-to-end Lean.
