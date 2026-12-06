# Both rank-four reconstructions at nineteen are excluded

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
consider the seven-dimensional minimum-span case.
The previous rank-four results reduce the remaining
effective configurations to nineteen singletons:
the [origin trade](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-ORIGIN-TRADE.md)
includes the remaining lower-count cases in these
centered searches. Formal Lean verification has not
been completed. This does not address the eight-dimensional
minimum span or the other parameter cases of the original
problem.

The moment equation $4v=36+8s+16n_0-3g_0$ leaves
restricted quadratic weights 48 and 64. At weight 48
the budgets are 11, 15, and 19 for $n_0=0,1,2$.
At weight 64 the only origin multiplicities are one and
two, with budgets 3 and 7.

## Balanced digit

The sharper plane occupancy bound (ten through zero,
nine away) and the exterior squared-energy congruence
leave ten or twelve magnitude-two sites outside.
The former has one magnitude-three plane entry; the
latter has only plane units. The positive origin cannot
be outside because its magnitude-four coefficient
would exceed the remaining allowance. The centered
plane mass is six or eight and has at most one
retained doubleton.

Both origin cases are anchor-free after centering.
They have 18 or 20 unit sites and 7 or 6 retained
doubletons, respectively. The
[balanced parity argument](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-TWENTY-ONE-PARITY.md)
still applies: writing the digit-one paired magnitude-two
indicator as an affine tangent function, its constant-zero
case requires zero linear part by the zero budget.
The constant-one case requires budget seven, a nonzero
linear part, and no radical zeros. In either case this
fixes the necessary pair singleton XOR condition. There
are 420 nonnegative radical mass vectors at the two
plane masses, counting all seven nonzero radical digits.

After the cubic-plus-flat intake and unsigned tests
there are 976,200 support pairs in 2,407 outer groups.
For each, the [modulo-eight prefilter](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-MOD8-RECONSTRUCTION.md)
matches the quartet mask, sign parity and total XOR.
Its digit-zero residue table also enforces the global
zero budget. It retains 434,344 residue tuples, each
specifying a support, mass vector, tangent phase and
four pair XORs. The full signed reconstruction
enumerates the doubletons at the prescribed occupancies.
Only those residue tuples are eligible. Exact
digit-one masks and digit-zero signed projections,
followed by the full palette if reached, leave no
complete match. Caching equivalent pair data preserves
the full digit-zero paired vector, digit-one
magnitudes and the signs where four magnitude-two
entries require odd parity.

The [balanced terminal log](w136-rank7-r4-balanced-nineteen-mod8-1318-terminal.log)
has both stages. The [balanced source archive](w136-rank7-r4-balanced-nineteen-mod8-1318.tar.gz.b64)
regenerates the tuples and runs the exact check.

## Positive digit

The ordinary exterior magnitude-two counts are 8, 10,
12. The plane excess energy allows two, one, or zero
magnitude-three entries. A positive outside origin can
also occur as the unique magnitude-four exterior
coefficient, with eight other exterior unit locations.
The centered plane mass is six, eight, or ten with
at most two retained doubletons.

At a singleton origin the centered data consist of
18 unit sites and seven doubletons. At an empty origin
they consist of 20 odd sites, seven doubletons and a
negative anchor. At a doubleton origin the anchor
cancels the doubled term there, leaving 20 unit sites
and six other doubletons, and it is safe to forget
the origin anchor for the necessary test. The exact
intake has 1,643,907 support pairs in 2,994 outer
groups.

The eight-sheet positive modulo-eight test checks all
1,643,907 supports and flags 7,938 with a modular
completion. This is only a necessary test. The complete
signed search had already ruled out 2,774 of the 2,994
outer groups directly. Exactly 2,088 flagged supports
lie in the remaining 220 groups. Regenerating **all**
modular completions there yields 87,424 XOR skeletons.
For each skeleton, the exact reconstruction tries every
possible marked origin on its designated anchor sheet,
and every doubleton placement of the required
cardinality and effective XOR. It then checks the
signed Walsh palettes and exact zero budget. It finds
no completion.

The [positive terminal log](w136-rank7-r4-positive-nineteen-mod8-1324-terminal.log)
records both the coverage split and the exact
reconstruction. The [source archive](w136-rank7-r4-positive-nineteen-mod8-1324.tar.gz.b64)
also gives a replay not depending on reusing the direct
groups: it regenerates the modulo-eight screening for
all supports and expands every modular completion for
each flagged row before the exact check.

The positive and balanced reconstructions are both
excluded. The origin trade transfers these exclusions
to the remaining lower-count cases, so restricted
polar rank four is impossible in this branch.

A [fresh source replay](w136-rank7-r4-positive-nineteen-mod8-1328-fresh.log)
regenerated the intake, screened all 2,994 groups,
and ran the single exact skeleton pipeline over all
flagged supports without reusing the direct-run
groups. It reconstructed **882,688** residue
skeletons across the 30 shard ranges and reached
zero complete spectra. The
[streaming source archive](w136-rank7-r4-positive-nineteen-mod8-1328-stream.tar.gz.b64)
includes a replay that retains only one temporary
skeleton file per worker.
