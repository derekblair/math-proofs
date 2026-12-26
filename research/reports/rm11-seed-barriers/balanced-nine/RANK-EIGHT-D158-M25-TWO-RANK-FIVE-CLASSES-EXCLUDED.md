# Two more rank-five classes are excluded

Rank-five classes 1 and 3 of the
[25-point signed eight-cut atlas](RANK-EIGHT-D158-M25-SIGNED-EIGHT-CUT-ATLAS.md)
are excluded. Ten of eighteen local classes are now excluded.
The 25-point branch and the balanced nonlinearity conjecture
remain open. This is written reasoning and exact integer replay,
not end-to-end Lean certification.

## Link the paired moments

The [radical-half capacity screen](RANK-EIGHT-D158-M25-PAIRED-CAPACITY-CLASS-TWO-EXCLUDED.md)
evaluates each moment marginally. Instead, form the sumset of the
five independent paired coordinates (active energy, inactive
energy, signed active mass, and the two centered cross sums).
Accumulate an exact reachable set, bounded by suffix minima,
maxima, and componentwise congruences. These bounds only prune
unreachable prefixes. A state limit returns unresolved, never an
exclusion. The other three checked moments are linear combinations
of these five; the joint test is stronger than the separate bounds.

The earlier result leaves class 1 at (k,q)=(16,1),(16,2),(18,0),
with two, three and three surviving slots respectively. The exact
joint test excludes seven of those eight slots. Class 3 had only
(k,q)=(18,0) with three slots; all three fail the joint test.

The limited pilot ran 210 slots, with 10 initial exclusions,
12 reachable moment sums, and 188 state-cap stops. Refining four
of those stops at a larger limit adds three exact exclusions
and one reachable moment sum. A reachable sum need not be the
Walsh transform of any physical correction support.

## Resolve the final class-1 slot

The sole class-1 survivor has k=18, p=8, q=0, radical z=16
and active bit 1. Its radical lies inside the five-dimensional
tangent space, so all four spatial lifts of each tangent site
lie in the same half. With q=0 each occupied fibre has the
centered sign and total count in {0,1,2,3,4}.

Enumerate the two halves separately. The 4,795 inactive and
309,570 active fibre-count choices have respectively 20 and 612
marginally compatible Walsh rows. No join satisfies the paired
palette on all 16 tangent pairs, even without the off-hull
conditions. This closes the class.

## Independent check of the class-3 slots

For z=25,26,27 the separate fibre-count join leaves 752,216,216
projected rows. For each, subtract its exact tangent moment
contributions. The other 48 radical pairs are all centered
zeros and share one local menu. Exact three-coordinate
reachability on those 48 pairs (both energies and signed
mass) misses every required residual. This is a separate
decomposition of the class-3 exclusion.

Use the previous moment archive and the included slot exporter
with M25_SLOTS=1 to regenerate the slot list. Run the joint
checker on it; recheck the four explicit stopped slots with
`--state-cap 50000`. The fibre and off-hull programs reproduce
the independent finite checks using the centered chart inputs.

The deterministic [replay archive](m25-rank-five-two-class-replay.b64)
decodes to a gzip with SHA-256 `2bc026c3e8b1622fa68d74bc09353496a17fcc523c653381813c833618a44e9b`.
