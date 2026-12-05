# The sole unmark is a ghost, exactly one old owner deficient

**Corrected models only.** Withdrawn logs marked LEGACY were
generated with a shadowed Boolean that incorrectly deducted Cp from
some no-Cp three-owner capacities. Corrected capacity is 3 without Cp,
2 only when the actual Cp support is contained. Legacy banks are not
part of the proof. The correction audit found two P24 and fifty P25
old multipliers that lost the target. All were replaced by fresh
rational certificates in the corrected model; P23 needed no replacements.


Same order62 isolated 14/14 host and mixed receiver capacity as PROOF.md
and JOINT22.md. Sole unmarked ghost is b=9; saturated olds have four
known lone edges each, and one old a has three. The remaining ghosts
10,11 are marked. No ghost inactivity assumption is used. Write f=0/1
for absence/presence of Cp, P=D+f and s for large-column surplus.
Old D-degree sum is exactly 26. Marked ghost-pair D incidence into any
k marked old owners, counting their mutual D edge twice, is at most
k+2: if the mutual edge occurs, no old is a common D neighbor, and
otherwise at most two are common by marked K2,3. The unmarked ghost
has at most 11-f D columns (w and its Cp lone edge if present also
use slots), and at most two internal ghost D neighbors. Thus
H≤24−f and 2P=26+H+2f implies P≤25. The gap 104−I equals
(P−21)−s and is nonnegative. At old a its part is at most one,
since a incident core forces ambient degree >=8+3=11.

## Projected banks

Use `python stock.py <P−21>`, no solver. The bank covers all
s=0 cases at each P, and many other projections. The respective
requirements for lifting weak projections (s positive) at P=23,
24,25 were 144,256,370 projections before ghost labels, or
203,358,515 after labeling Cp-target possibilities. A projection
for t=-1 includes no Cp and Cp to a marked ghost, interchangeable
under relabeling before a target is fixed. A target t≥0 identifies
the exact old owner.

## Labeled model

`ghost_high.py` uses a nonnegative integral stock per actual labeled
support and exact old ambient-mask inventories. The possible large
support sizes are 3..3+s, with 17−(P−21) large columns, and their
sum of support sizes less 3 per column is exactly s. All marked
owners have one fixed singleton A; optional Cp is lone at b and
nonlone at its target. Allow separate nonnegative degree debts at a
and three ghosts, sum 104−I. Old D-degree is three except for a
where it is two. Degrees, budgets and inequalities count actual
columns by support, not weighted owner incidences, unless the
explicitly weighted retention bound says otherwise.

Initial model uses the same D simplicity, marked D triangle and
K2,3, root-retaining, star Hall, exact paired old masks, and
3/4-owner clean exchange rules as JOINT22.md. Upgrades:
* Prior nonadjacent old pair overlap bound from
  r9-row-ledger/price.py and inactive-d19-all-marked/RESULT.md.
  Overlap includes true D and all large support; Cp never hits
  two olds, since b is a ghost.
* If two marked owners have a common marked D neighbor, the
  singleton leaves are nonadjacent: both have a forced lone
  edge to the corresponding common singleton leaf. Therefore
  identical triple multiplicity at most one over a support
  containing this pair. If every pair on a large entirely marked
  support satisfies it, even one such column is forbidden.
  `AllMarkedCoverExchange.column_forbidden` checks the latter
  exchange in Lean, allowing a different common neighbor for each
  pair. Positive auxiliary flags encode the two-hop condition.
* In a three-owner set Q, all D pairs are pairwise intersecting,
  so they and all exact Q-triples (and Cp if contained) can be
  kept together: true lone D incidences prevent adjacency,
  and the optional Cp lone endpoint forbids all X–Cp edges.
  Thus at most three such columns. In a four-owner set, large
  supports form a clean set by three-wise intersection; one
  may include any D triangle's edges, again pairwise intersecting
  and each meeting all large supports. At most four together.
* Stronger weighted/flagged retention at a ghost g: N(g) is
  clean by K4-freeness and the common-neighbor nonlone condition.
  It consists of w and exterior neighbors, with w anticomplete
  to them. An old u (w–u core) may be kept if u has no lone
  exterior hit and at most one exterior hit in N(g). Any
  independent set of such safe old owners may be kept
  simultaneously. For each old count a known nonlone hit as one
  and any potentially lone hit as two. A weight less than two
  certifies safe retention. Known nonlone includes all large
  incidences at saturated old receivers, and at any old when
  a chart neighbor shares that support (triangle witness);
  a Cp hit at an old target is nonlone by definition. The
  flagged form sets a 0/1 bad flag only where weight is ≥2.
  For independent kept K, sum of these flags over K plus degree
  debt at g is at least |K|. Both aggregate and flag forms are
  in `LoneWeightedRetention.lean`, kernel checked with standard axioms.
* The unique deficient old a is the only possible rank-nine
  co-sender adjacent to a receiver along w's link. Adjacent
  ghosts cannot be such co-senders because they have no chart
  edges to another owner, regardless of core activity. Split
  into no positive co-sender at a (equivalently for this branch,
  all relevant adjacent competitors absent), or a positive
  rank-nine co-sender at a. In the first branch all selected
  receiver positions can use the independently positioned
  rules. No additional assumptions on a are imposed by label
  rank=8 in code. In the second, known three lone edges force
  dG(a)=12 and all remaining ambient incident edges in the core.
  Thus forbid all-old independent large supports even through a.
  In the nine-link at a the roster is w, d old chart neighbors
  and 8−d exterior core neighbors. The chart neighbors are
  independent by K4-freeness with w and a, w misses all exterior,
  and the chart–exterior edges are exactly the mask totals.
  The remaining exterior–exterior edges are at most
  floor((8−d)^2/4) by Mantel. Thus if the positive core
  score 2eC(a)−27>0, the mask sum is at least
  14−d−floor((8−d)^2/4).
* Optional atlas sharpening on the same branch: the three
  known lone neighbors of a are ambient-isolated in its link.
  Therefore the established order62 isolated dG12/rC9 census
  applies to a as well. Its 12 old ambient 14-edge and 2 old
  ambient 15-edge charts (16 rows allowing distinct core edge
  counts) give 14 distinct ambient masks. `positive_atlas.py`
  enumerates all rooted profiles at w, with arbitrary ordering
  of the d common neighbors and prescribed zero mask when Cp
  targets a. This sharper branch uses the existing atlas
  completeness, not a new assertion that one of the rows is
  realizable.

The objective is measured in quarters, and every true host has integer
cost. Exact real dual bound greater than the largest possible integer
cost ≤3 suffices. Since the cost is a multiple of the gcd of all
coefficients, replay uses the largest multiple ≤3, no float threshold.
The flags, LP debits and mask variables need not be integral in the
relaxation; host structural implications involving them are justified at
their integral witnesses.

## Verified P23 coverage

`python ghost_p23_replay.py` verifies 170 initial rational dual
covers, 61 dual covers after splitting 33 residuals by possible
rank-nine competitor, and all final five rank-nine possibilities
by the Mantel mask lower bound. Every multiplier checked as exact
rational inequality. Together with the projected stock bank, all
P23 cases are covered, including different I. See
`ghost-p23-replay.log`. This is a capacity-safe receiver charge, not
a new end-to-end Lean theorem. To regenerate:
`python stock.py 2 --regen`, `python ghost_high.py 2 --regen`,
`python ghost_rank.py 2 --regen`, and
`python ghost_positive.py 2 --regen`. The generated banks are
independently solver-free when the regeneration switch is absent.

At P24 and P25, `ghost_project_rank.py` and `ghost_project_atlas.py`
give additional exact projected coverage; joint work in
`ghost_residual_atlas.py`. Full counts and remaining cases should be
read from finished replays only; an unverified 'weak' printed by an
optimizer is not a graph.

## Pruned old stars, root-free retention, and several safe hits

For an old center g, N(g) has w, the chart neighbors of g,
and exterior neighbors. Choose an independent kept old set K
outside N(g), and first delete every chart neighbor of g
adjacent to any member of K. Let M be the set deleted.
The surviving base is clean (a subset of N(g)). The only
possible base hits at u in K are w (core, hence nonlone) and
external hits. w misses all exterior hits. Thus the same
weighted/bad condition applies, with extra debt |M|:
  |K| ≤ (12−dG(g)) + |M| + number bad in K.
The separation variant flagged_budget_of_separation in
LoneWeightedRetention.lean formalizes this with a retained
base that can include non-hit chart vertices.

One further sharpening: instead of requiring at most one
exterior hit, require no lone hit and all exterior hits
pairwise nonadjacent. The Lean wrapper
flagged_budget_for_pairwise_holes allows exactly this.
For each chart neighbor v of a retained old u, if every
exterior hit of u within the star also hits v, then all
of those incidences at u are nonlone (triangle u–v–X),
and every two exterior hits are nonadjacent (otherwise
K4 with u,v). Thus the bad flag at u is bounded above by
the number of its exterior hits missing v, for each v.
The flag chosen in the actual graph may be one only when
there really is a lone hit, or two adjacent hits, so all
these bounds and the earlier weight bound hold at once.

A different safe enlargement discards w from N(g)
but retains all remaining chart neighbors M. Every
additional frame owner outside N(g) with zero exterior
hit may now be kept even if it has edges to other retained
frame owners: all such frame owners belong to clean N(w).
Any triangle involving a newly kept owner and an exterior
vertex is impossible. The resulting root-free count
says that the number of potential kept owners is at most
(12−dG(g))+1 + number of owners hitting the exterior.
See PrunedAndRootFree.root_free_budget, standard axioms.
In the model the hit indicator is 0/1 and bounded above
by the actual count; one can select its actual graph value.

Final pruned/strong tier validation always replays original
sparse rational multipliers, not the optimizer's warnings,
float objective or primal solutions. Optional optimizers can
drop pure nonnegative slack columns as inequalities; their
solutions must pass the exact full-matrix replay and objective
threshold. The old ambient charts and source receiver policy
remain unchanged.

The s=1 branches replay without any pair-receipt promotion:
P24 has 5 prior and 10 exact pruned duals; corrected P25 has
17 pruned duals and two level-10 duals. See the current full replays.
At s=2, P24 has 89 winning duals (39 prior, 1 pruned, 49
stronger), and corrected P25 has 89 winning level-10 duals.
No P24/P25 case with s<=2 remains after the projected reductions.
Higher s are tracked separately. Use
bash ghost_2425_replay.sh [24 or 25] for fully populated banks.

P24 finished including s=3 (all 118 final branches have winning
level-10 duals); see ghost-p24-replay.log, P24_COMPLETE. At P25 s=3,
several large float duals did not convert exactly by independent
continued-fraction rounding. They were repaired using a verified
lower bound, not an optimizer's claimed objective: project inequality
slack multipliers to the correct sign, find all violated physical
columns, and for each choose a positive-only inventory row with a
positive coefficient in that column. Subtract the same exact rational
epsilon from those rows; every column LHS only decreases, and the
maximum violation divided by its selected coefficient gives a
sufficient epsilon. The full exact checker still decides acceptance,
including the lowered RHS objective. The corrected result at P25 s=3 is 125 exact duals.

At P25, the corrected s=4 bank has 172 exact duals.
Numerical conversion misses may be repaired with
the same exact downward method, using fixed-denominator dyadic
rounding before the shift. The abstract coefficient inequality
is kernel-checked in DualDownwardRepair.column_le (standard axioms).
After the projected branches, the complete P24 bank has 222
winning dual branches. The corrected P25 bank has 405 winning
dual branches. In both,
receiver pair promotion is unnecessary. The solver-free verifier
enforces the full case keys and rejects a weak branch.

Combining the previous saturated and P21/P22 packages with
P23–25 here covers every source in the isolated 14/14 configuration
with exactly one unmarked owner (old or ghost) and at most one old
owner whose known lone count is deficient by one. This does not
cover two or more deficient olds, larger old deficiencies, or
multiple unmarked owners. The result is still a capacity-safe
unit receipt using the established mixed receiving policy, and a
paper host-to-model proof plus exact rational certificates with
the indicated Lean lemmas, not an end-to-end Lean theorem.
