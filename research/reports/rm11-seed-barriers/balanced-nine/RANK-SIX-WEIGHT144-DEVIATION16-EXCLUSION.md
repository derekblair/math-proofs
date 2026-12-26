# Deviation sixteen is excluded for rank six, weight 144

The [high-flip checks](RANK-SIX-WEIGHT144-DEVIATION16-HIGH-FLIPS.md)
excluded four through eight flips in the rank-six weight-144
residue for balanced nine-variable nonlinearity 242. This note
excludes the remaining zero- through three-flip cases, completing
the deviation-sixteen exclusion. Larger deviations remain open.
This is an exact finite replay with written reductions, not a
Lean certificate.

## Faster scalar census

A root with sixteen deviations and w flips has 16-w support
sites. Enumerate its exact affine support shapes and the
restricted alternating Gram forms as before. In addition,
two candidate Gram forms with the same spatial quadratic sign
on the support give the same signed Walsh correction vector
before multiplication by their respective dual sign functions.
Compute that correction only once for each support, flip
marking, and sign restriction. Its modulo-three support does
not depend on the dual sign. At a direction of correction
magnitude greater than six, the allowed mean lower bound -14
forces its final sign to be positive; two 64-bit masks check
this before the full scalar dynamic program. These are exact
rearrangements and necessary filters, not approximations.
The heaviest census concerns two flips at full affine rank:
372,823,360 possible shape, flip-mask and Gram choices before
the exact filters. It leaves 48 ordered means, all at m=q=20,
in a single affine orbit. The tight signed replay finds no
individual row. The scalar census gave the same ordered means
with ordinary and native-popcount builds.

## Smaller cases and pure exterior rows

As in the earlier checks, m is the number of lows and q is the
compulsory ternary-active count. The low surplus is m-q; the
three remaining rows have combined occupied weight
116 - m/2 - 2w. A pure exterior plane requires an even count
of at least two tags from each row. In zero flips at rank four,
there are three pure exterior planes and each point lies in
at most two of them, forcing at least three tags per row.
All three scalar budgets in that case are too small.

An exact signed row atlas and local-menu joins settle small
surplus cases. For low-count branches with larger surplus,
use a mean-preserving marked-tag atlas and its scalar profiles,
then an affine orientation join wherever scalar constraints
alone leave a triple. Two-flip rank five with 14 active
positions uses the small-row obstruction at 20 and 24 lows.
At 20 lows a row with at most two tags must exist, but the
atlas has none. At 24 lows, the required small row must have
at most three tags. Every row needs at least three, and every
three-tag row needs at least three interior sixes. With nine
or more exterior tags, the budget allows at most one interior
low, contradicting even one such row.

Two directions need a larger-row arithmetic exclusion before
the orientation stage: zero flips, rank six, (m,q)=(28,16);
and two flips, rank five, (m,q)=(28,14). In the pure exterior
banks, if e,F,T are the exterior tags and interior sixes and
tens of one row, its weight is

    (64 - q + F + 3T - e)/2.

For any e beyond the atlas cap four, enumerate all
hypothetical profiles from that equation, even weight, and
the elementary interior counts. None enters a budget-compatible
scalar triple. Hence the affine join may use the four-tag atlas
without assuming all rows small. The two branches leave three
scalar triples each, and no feasible orientation. At two flips
and rank five with (m,q)=(28,20), 13 scalar triples similarly
leave no orientation.

## An exact mixed exterior replay

In one orbit at zero flips, rank five and (m,q)=(24,16), the
exterior includes both mean -8 and mean -2. Record these marks
with different colors. The exact signed row check enumerates
all possible rows of at most four tags; every tagged sector
costs at least two of the eight available surplus lows.

Group rows by their complete magnitude histogram at **each**
mean, as well as weight and the two types of tag counts.
For each mean, a finite dynamic program combines its allowed
local triple menus over all positions of that mean, tracking
the full aggregate magnitude histogram and precise cost.
A three-row histogram passes only if all those histograms and
the exact global weight and cost can match. The calculation
leaves 81 classes and one combined scalar triple. Its weights
are 20, 40, 44, and the 20-row has no pure tags, whereas the
other two each have two. Their pure tag sets must therefore
coincide to avoid a singleton at any pure sector. Exact
affine expansion of the atlas rows finds no such pair of masks.
The mixed scalar condition is deliberately a relaxation of
orientation; the final mask test is exact.

## Replay

Run **python3 rank-six-144-t16-low-flips.py**. It builds the
exact affine-compression and signed-row helpers from the prior
reports. The new scalar implementation is
**rank-six-144-gram-phase-fast.cpp**.
The mixed check uses **rank-six-144-t16-mixed-replay.py**
and **rank-six-144-t16-mixed-oriented-join.cpp**.
