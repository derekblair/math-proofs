# Six robust marks: any at-most-four-mark rooted twig joined to a caterpillar

Let a physical cubic six-mark tree have every marked cut at least
four. Suppose a separating edge has an arbitrary rooted tree on
at most four marks on one side, and a caterpillar on the other:
a shaft carrying monochromatic off-path twigs leading to the far
cherry. Then the whole tree admits a proper Klein-four nonzero
coloring with zero load at every mark. Neither side is bounded
in order. The first twig need not split as a (2,4) pair of
sisters and may have arbitrary many literal branches. This
does not claim a theorem for a five- or six-supported arbitrary
twig, or for general trees on six marks.

## Exact basal coverage

Use the exact earlier ordinary four-mark root table
four_mark_16digits.txt, SHA256
92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7.
Its 2,871 rows encode all joint normalized physical load profiles and
clipped pinned cuts on at most four supported labels, modulo relabeling
and the prior safe exclusions. The fourth marker load is inferred
from the first three 2-bit coordinates by normalized total xor 1.
Each cap entry pins the outside stem endpoint to zero; obtain
pin one by complementing the marker mask. Embed all rows directly on
four of six labels, relabeling both colors and caps together.

If a twig has a pure pair period, namely actual invariance under both
independent nonzero hue translations at that pair, the prior
robust-five reduction solves the original tree. Merge that pair;
the new marked cuts were original cuts. Solve the merged instance,
then use the exact local period at the actual stem hue to cancel
the two split loads without affecting any other mark. Consequently
a no-flow tree has no such rooted twig. Period pruning is on actual
colorated load profiles, not a shape heuristic.

We retain the full profile and the twelve costs of the six singleton
masks and complements, stored as a projection of the exact cap
array. These costs commute exactly with arbitrary mono appends:
each retained pair of pin entries updates pointwise using only
its own two prior pins. Singleton.lean kernel-checks this
commutation at arbitrary length with no axioms. Discarding the
other cuts does not assert they hold; a qualifying disjoint
would be inconclusive, since the singleton tests are only necessary.

The table projects after canonicalization to 1,053 distinct legal
root seeds: 1, 2, 27 and 1,023 respectively at support sizes 1..4.
The earlier full (2,4) projected closure already contains 509
such full-four basals. The other 544 become new seeds, retaining
either original support size or any legitimate label renaming.
Exact independent literal decoding verifies the full seed count
and membership of every row. The left basal profile has width
at most 64, by the normalized four-mark ambient (indeed at most 63
after period exclusion at full-four support), so it is small.

## Delta closure and exact joins

The known earlier full (2,4) projected closure contains 301,169
exact small states. Its source archive is
Six-Mark-Pair-Four-Projected-Sisters.tar.gz, SHA256
2e8b4933e2e0649b0e09f3735ade21fa8bdfdea164c88f310942c5e739cec141.
Iterate the exact mono update on the new seeds, quotienting by
simultaneous marker relabeling and retaining only period-free states
of width at most 512. Exact color width is monotone under mono
appends because each palette orientation injects the old profile
into the new one. If a transition lands in the known closure it
need not be reexplored: every eligible successor of an earlier
state belongs to the known closure. The independent checker
reconfirms this individually on the old archive, and verifies
every live successor of the new states in one or the other family.
There are 121,510 new states and the combined closure is 422,679.
The independent checker regenerates all 320,823 eligible overwide
graft of a new state and validates its exact retained caps.
No bound on literal length is assumed, only saturation.

At every separating edge of a no-flow instance the two full normalized
load profiles are disjoint, hence their widths sum to at most 1024.
This is because a common record cancels at every mark when both
stem colors are normalized to 1. At the right end suppress mono
cherries until its cherry is mixed; otherwise the entire right
arm would use one mark and the overall tree at most five. The
right state starts at width 2 and mono suppression is exact in
both color and pinned cuts. The formal finite separator argument
in Separator.lean gives either a balanced edge of two widths
≤512 or a jump from a small left state across one mono to a width
513..1022 left profile with a still small right arm. The right
width is at least 2. The exact right closure of 206,628 small
states comes from the verified All Caterpillars packet (archive SHA256
dece52ae35d88d63b1bb17e0f9e74adba9cb05c751b1d83d8e26046f8f1d11fe).

If the balanced left state belongs to the old projected closure
or the jump's originating small left state is old, both candidate
pairs are already covered by the corresponding previous exact
joins. This does not assume that an old physical twig stands in
for any untested new twig: both the normalized profiles and tested
singleton cut entries must agree exactly. For each genuinely new
state and each new graft check all possible right relative label
permutations. Both sums of the two parts' pinned costs for each
singleton cut must be at least four (minimize over the freely chosen
pin of a temporary degree-two stem subdivision). Compare whole
exact color records, not single-label color marginals. The scans (51,889,169 balanced and 87,831,520 jump placements)
are exhaustive for the new balanced and jump cases; no surviving
disjoint was encountered. Full checked counts are in the run logs.
Lean checks the local projection and separator, not the entire
C++ census or physical graph proof.

## Replay

Use little-endian C++20 and Lean 4.27:
`LEAN=/path/to/lean bash replay.sh CATERPILLAR-DIR PROJECTED-DIR four_mark_16digits.txt`.
The two directories are extracted prior main archives, supplying
their source generators. Optionally supply CATERPILLAR_DATA and/or
PROJECTED_DATA for the previously regenerated data; hashes are
always checked. Use an isolated workspace TMPDIR with at least
250 MiB free.

In this repository, the replay inputs are the sibling directories
[prescribed-cdc-six-mark-all-caterpillars](../prescribed-cdc-six-mark-all-caterpillars/)
and [prescribed-cdc-six-mark-pair-four-all-overlaps](../prescribed-cdc-six-mark-pair-four-all-overlaps/),
and [four_mark_16digits.txt](../prescribed-cdc-b0-two-edge-four-mark-middle/four_mark_16digits.txt).
