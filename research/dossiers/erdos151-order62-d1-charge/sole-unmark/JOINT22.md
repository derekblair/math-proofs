# P22 / I104, exactly one deficient old and one unmarked owner

This extends the scope and receiving policy in PROOF.md.
The distinguished old a is the unique old whose known lone stock is
three; each other old has four. The unique unmarked owner b need not
equal a, and may be a ghost. The 45 prior weak projections encode a
and the Cp core target if it is old; they do not specify b. There are
625 refinements: put b in each of the nine old positions or at a
canonical ghost, and choose Cp absent or targeting the distinguished
old or a symmetry representative of a ghost, as applicable. The only
ghost symmetry used is relabeling all three ghost positions. Cp cannot
have its endpoints equal.

The following exact nonnegative integer variables describe any host;
using nonnegative real variables is only a relaxation.

* Each actual true D support is one two-set of nonadjacent owners.
  Two distinct D columns with the same support, together with the A
  column of a marked endpoint (which exists since there is only one
  unmark), give three pairwise nonadjacent replacements for two
  owners. Indeed all three exterior pair adjacencies would contradict
  a lone incidence at their common owner. Thus each D coordinate is
  at most one. The model does not require excluding a D column with
  the same support as Cp.
* All large supports are now actual labeled subsets of the 12
  owners. P22 / I104 gives 16 large columns with exactly one excess
  incidence, hence fifteen triples and one quadruple. An independent
  all-old support avoiding a is impossible: every such host incidence
  is core for a large column at a saturated old. Such a column could
  be added cleanly to the 12-owner frame. The unsaturated old a need
  not follow the marked eight-link atlas; it still has exact incidence
  count because I104 saturates every owner's ambient degree12.
* Exactly one singleton A at each owner other than b. Cp (if any)
  has lone endpoint b and its other endpoint q. Known lone stocks
  give old D degree 4 - [u=a] - [u is marked] - [u=b and Cp].
  Exact saturation gives D plus large incidence
  11 - ambient chart degree - [u is marked] - [u is Cp endpoint].
  The other fixed incidences subtracted here are the edge to w
  (one) and the internal chart neighbors. All slot equations are
  independent of whether a ghost is active in the triangle core.
* Rooted marked ambient eight-link masks at saturated olds are
  exactly those of the previous projection. Cp contributes a zero
  mask at a saturated old Cp target. No other old support inference
  depends on a ghost's core status.
* Apply prior marked D triangle and K2,3 exclusions only to supports
  entirely among marked owners. No extrapolation to the unmarked b.
* For u and any independent kept old set K avoiding u, the stock
  inequality in RootRetainedDegree.budget_of_star gives
  hit-count >= |K| - chart_degree(u), since degree12. This count is
  over distinct columns, not summed incidences into K. Cp contributes
  one precisely when its other endpoint belongs to K; singleton A
  never contributes for such K. Ghosts are allowed as the star center
  u but never as kept K vertices. This holds for true ambient
  supports, not necessarily support incidences in the core.
* Star Hall: for each owner u in a chosen set Q of size 3–5,
  the columns through u contained in Q are clean by the shared
  neighbor and K4-freeness. They have no edges to frame owners
  outside Q. Hence there are at most |Q| of them, counting A and
  fixed Cp whenever applicable. We include just cuts with a large
  support variable.

The receiver objective is the already scoped degree≤1 mixed policy
from PROOF.md and stock.py, in quarters. Cost >=4 yields a safe full
unit; a positive Farkas certificate with zero objective gives no
host. Rational inequalities are replayed without LP (LP only proposes
multipliers). This file describes the model, not a claim that every
row currently closes.

Replay from this directory: `python joint22.py`. To generate via
SciPy/HiGHS: `OPENBLAS_NUM_THREADS=1 python joint22.py --regen`.
A generated prefix can continue with `--regen --resume` at a
verified restart, using unchanged variable/row order.

## Four-owner strengthening (only for weak first-bank rows)

For any four owners Q the large columns supported in Q form a clean
set: any two supports intersect, giving a common neighbor, so no lone
edge joins the pair; any three supports share an owner, so a triangle
would form a K4. Every D pair supported in Q intersects every one of
these large supports. The relevant incidence of the D column is lone,
so there is no edge from it to any such large column. Any star of D
pairs in Q is pairwise nonadjacent by the same reasoning. Thus the
large columns together with any D star in Q give at most four
columns, by retaining all other frame owners. These cuts use no
assumptions about which owners are marked, saturated, or active.
The stronger model also excludes D at the exact Cp support: if both
columns exist, the singleton A at the marked (nonlone Cp) endpoint,
the Cp column, and the D column are pairwise nonadjacent, giving a
three-for-two replacement. For the Cp–D pair use the lone D
incidence at their common owner; for Cp–A and D–A use the lone
singleton incidence at the marked endpoint.

Replay second bank: `python joint22_strong.py` (generation:
`OPENBLAS_NUM_THREADS=1 python joint22_strong.py --regen`).

## Exhaustiveness for an old unmark with exactly one deficient old

For b old, the eight other old owners are marked. Their total D
incidence into the three marked ghosts is at most 8+2(3−s), where
s is the number of internal ghost D edges: no common marked-old
neighbor for a ghost D edge, at most two for the other ghost pairs.
The lone unmarked old contributes at most three cross incidences.
Adding the two incidences for each internal ghost D edge gives
total ghost D-degree H≤17. The exact old D sum is T=27−f from
the known lone stock (one deficient old). Therefore
2P=T+H+2f≤44+f and P≤22. This uses no ghost inactivity.
Since P≥21, the existing P21 and I103 banks plus the present
I104 bank exhaust this one-deficit case whenever the sole unmark
is old. A ghost unmark permits P≥23 and is not covered there.

## Exact result

All 625 decorated cases are covered. The first bank yields rational
lower objective at least 4 in 620. The five weak rows (zero-based
indices 238, 239, 246, 247, 250, all chart19 and a=8) have rational
lower objective at least 4 in the strengthening. The combined
solver-free verification printed JOINT22_EXACT_REPLAY_COMPLETE
(see joint22-replay.log). This is a capacity-safe charge conclusion,
not elimination of the graphs individually or an end-to-end Lean
proof. The Lean root-retaining inequality is an input to the written
host-to-model reduction.
