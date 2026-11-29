# Mixed-book cuts for isolated 14/14, one unmarked owner

This concerns the order-62 no-clean-13 host, a source w of ambient
degree twelve and minimal Ramsey core degree nine, 14 edges on the
nine old owners in both ambient and core links, and three ambient
isolated ghost owners. Exactly one owner is unmarked. Let L(u) be
the known true lone stock (singleton at a marked owner if present,
true D edges, and the lone incidence of a possible Cp), and write
Delta = sum of (4-L(u)) over old owners. The retained hypotheses and
the previous one-unmark package use this same known stock, not the
total actual lone degree. Here Delta >= 2. No ghost inactivity, local
old-chart labels, or global novelty assertion is needed.

## Promoted supports and total stock

B is empty (it needs two unmarked owners); there are 11 singleton
columns. The at most one Cp can be promoted to a two-owner edge in
the support graph, with one of its incidences lone; all other such
columns are true D and lone at both owners. Put P = D + Cp and put
c=1 only if Cp exists and its nonlone target is old. If present its
lone source is the sole unmarked owner h. The augmented support
graph is simple: a repeated true D, or true D at the Cp support,
together with the singleton of a marked endpoint would be three
independent replacements for two owners. In the mixed case choose
the marked nonlone Cp target: it and the true D each have the
requisite lone shared incidence for every exterior pair.

Any selected pair of A or augmented D columns sharing an owner
is nonadjacent: at least one of the shared incidences is lone.
In particular the previously proved marked D-pair leaf rule,
marked triangle prohibition and marked K2,3 prohibition still
apply. These only use true D inside the marked ground set anyway.
The usual marked leaf rule says that an augmented edge of two
marked owners forces a lone edge between their singleton leaves:
adding the two leaves and that column replaces two owners, and
the only possible blocking edge in the triple joins the leaves.

The baseline exterior stock bound remains P >= 21, from 49 total
exterior vertices, exactly 11 singleton and P two-owner columns,
and all others of arity at least three, with total occupancy I <=
104. At P=21 it forces I=104 and all other columns to be triples.
Let T,H be the respective augmented incidence sums into old and
ghost owners. Then T+H=2P. If h is old, T+Delta=28+c; if h is a
ghost, T+Delta=27+c. The 4−L deficits subtract once each. Promotion
restores the Cp lone incidence already counted in L and adds one
to its old target exactly when c=1.

## Mixed-edge book inequality

If h is D-adjacent to a marked a (in the promoted support graph),
then h and a have at most one common marked D neighbor. To see
this, let u be a common marked neighbor. The three supported
columns of the triangle {h,a,u} are independent. The singleton
of a misses the two that meet a, so the only way those four
exterior vertices can obstruct a clean replacement over three
owners is a lone edge between singleton(a) and column(h,u).
Also singleton(a)–singleton(u) is lone from support a–u. If v
were a second marked common neighbor, singleton(u) and
singleton(v) would be nonadjacent (they share singleton(a) and
the edges to it are lone). The crossed pairs singleton(u)–
column(h,v), singleton(v)–column(h,u) are nonadjacent for the
same reason. The two h columns themselves are nonadjacent, and
each such column misses its corresponding singleton. These four
vertices now replace three over {h,u,v}, contradiction. At most
one pseudo-Cp throughout guarantees the shared-incidence rule.

## Ghost h: cut through a marked ghost's book

Write a,b for the two marked ghosts, z for the number of
h-to-marked-ghost edges, and s for the edge ab (0/1). For i=0,1,2
write d_i for the number of old contacts of h,a,b, respectively.
For z=1 choose a as the h neighbor. The ghost incidence sum is
H=d0+d1+d2+2(z+s). Let E be the number of old–old support edges,
so P=E+d0+d1+d2+z+s.

* z=0: marked pair a,b have at most 2 common old neighbors,
  or zero if adjacent; d1+d2 <= 11−2s. Hence H <=20.
* z=2: each of h,a and h,b has at most one common marked old,
  by the mixed-edge book. Summing the pair overlaps over the
  nine olds gives d0+d1+d2 <= 9+(2−2s)+1+1. Thus H<=17.
* z=1: the mixed-edge book gives d0+d1 <=10. Put Q equal
  to the olds outside N_D(b); |Q|=9−d2. Every old–old support
  edge meets Q, since two neighbors of marked b cannot form a
  marked support triangle. Thus E is at most the sum of the
  old–old incidences in Q (counting possible internal edges
  twice). These olds have at most 3 each, plus the single total
  Cp credit c, less the incidences to ghosts. Merely using
  E <= 3|Q|+c is valid. Since the h/a old union has at least
  d0+d1−1 members, it contributes at least d0+d1−1−d2
  incidences in Q, giving E+d0+d1 <=3|Q|+c+d2+1.
  If s=1, all d1 neighbors of a lie in Q and at least d0−d2
  of h's neighbors do. Count these as separate incidences:
        E+d0+d1 <=3|Q|+c+d2.
  This implies P+H <=43+c, and hence
        3P+Delta <=70+2c.

The exact arithmetic consequences are kernel-checked in
MixedBookStock.ghost_stock_breakpoints. In particular P<=23
as soon as Delta>=1. For Delta>=2, P23 forces an old Cp
target, Delta<=3, and only (z,s)=(0,0),(0,1),(1,1);
z0 requires Delta=2,H=20. The finite augmented-support census
top23_shapes.py enumerates all these regimes, using no ambient
chart filter. Its coverage follows by sorting the 3-bit ghost
contact masks of old vertices, trying one representative target
in each equal-mask class (all perms preserve the current
partial graph), and enumerating all old–old edge sets up to
their remaining degree caps. It finds 624 labeled rows under
these symmetries, all at z0, mapping to two support shapes.
Deduplication validates an explicit h-preserving isomorphism
for every discarded graph (all A markers otherwise present).
Each of the two shapes fails the generic exterior exchange CNF,
verified by positive RUP. Thus P<=22 in this entire ghost case.

## Old h: highest stock P22

There are eight marked olds and three marked ghosts. Let s be
the number of ghost–ghost edges. Summed marked-old contact
multiplicity is at most 8+2(3−s) by the marked ghost-pair
overlap bounds. Add at most three contacts from h and both
incidences for every ghost–ghost edge: H<=17. Therefore
2P<=45+c−Delta. For Delta>=2, P22 forces Delta=2, an old Cp
target, and H=17 (Lean arithmetic old_stock_breakpoints).

Equality requires h meet all three ghosts. The additional
Cp edge to its old target spends its fourth augmented incidence.
Every marked old has exactly one or two ghost contacts, and
there are exactly two old double contacts at every nonadjacent
ghost pair. If s=2 then the sole nonadjacent ghost pair already
has the middle ghost as a marked common neighbor and can have
at most one common old, a contradiction. Thus s=0 or 1, and
we may relabel the ghosts so the optional single edge is fixed.
The remaining degree capacity at all eight marked olds is
3 minus the number of ghost hits, including at the Cp target
because its extra credit was spent by the Cp edge to h.
The exact census old22_shapes.py tries all such masks, target
types, and admissible remaining old–old support edges. It
finds no s0 support and 24 s1 supports, all transferring to
two support shapes by verified h-preserving isomorphism.
Both fail the exterior exchange CNF with positive-RUP
verification. Thus P=21 for all old h with Delta>=2.

## Meaning of the exterior certificates

Each support creates one distinct exterior vertex, and each
marked owner creates one singleton exterior vertex. Edge and
globally lone-edge Booleans are supplied by the actual ambient
graph. Shared-owner external pairs are nonadjacent; a marked
support edge forces the corresponding singleton pair lone.
Triangles are represented by conjunctions of the three edges
(with no triangle edge lone), and K4 is prohibited. For every
selected exterior set whose support union is smaller than the
set, it cannot be clean: keep the other owners of N(w) and
replace the union by the chosen exterior vertices. The cross
cut has no edges by exact support, and N(w) is clean. So the
set must contain a lone edge or a triangle. The CNFs use only
selected overfull sets of sizes up to five (up to six in the
broader variant); omission merely relaxes. No truth of SAT
output is interpreted as realization of an ambient host.

Reconstruct the shape banks and CNFs and check proofs without a
solver:
  python top23_shapes.py
  python old22_shapes.py
  python top23_replay.py
  python old22_replay.py

MixedBookStock.lean checks the generic incidence-counting and
numeric stock reductions with standard axioms. The actual graph
reductions, chart-independent shape exhaustiveness and positive-RUP
CNF checking are not end-to-end Lean.

## Stronger exchange when the single pseudo-D really is Cp

Keep the physical support {h,t} of Cp for all exterior–exterior
adjacency rules. For a clean replacement argument, however, its
support may be reduced to {h}. The only possible crossing edge
between a selected exterior set and the retained frame is then
Cp–t. This edge is nonlone, and there cannot be a crossing triangle
with only one crossing edge. So one can retain t whenever other
selected columns do not hit it. The general unique crossing-edge
union and replacement facts are kernel-checked in
PseudoLightExchange.clean_union_bridge and .overfull_pseudo.

If a true D column joins h to a marked u, select it together with
Cp and singleton(u). All but one possible exterior adjacencies
are prohibited by shared physical support. Its effective support
union is only {h,u}. Thus the Cp–singleton(u) edge has to be
globally lone. The singleton leaves of all true D neighbors of h
are therefore pairwise nonadjacent (they share Cp as a lone
neighbor). The marked-support leaf rule now shows:

    The true D neighbors of the Cp source h are independent in
    the marked augmented D graph.

### Analytic checks of the highest two stock eliminations

For old h at P22, H17 forces its three ghost edges to be true D
because the Cp target is old. The pseudo-light rule now directly
forbids any ghost–ghost D edge. There are six old double hits and
two old singleton hits. Four true marked-old TT edges are needed,
in addition to the Cp edge. Every such edge meets a singleton,
since any two doubles share a marked ghost. A singleton can meet at
most one complementary double: two such doubles would share their
two ghost endpoints and that singleton, violating marked K2,3.
There is at most one singleton–singleton edge. Total at most three,
a contradiction. Thus this top-old exclusion needs no case census.

For ghost h at P23, z0/H20 forces all old owners to meet h and at
least one marked ghost. Hence every old–old edge must meet the old
Cp target t, by pseudo-light independence. The target has capacity
at most four, and at least two ghost hits, so it cannot supply the
required 3+s old–old edges.

For ghost h at P23 and z=s=1, use the complement Q of b's old book,
write q=|Q| and F for the number of TT edges internal to Q. Counting
a Q-internal TT edge twice gives the stronger mixed cover:
    E+F+d0+d1 <= 3q+1+d2.
A Q owner with an a-contact has at most one TT neighbor in b's book
because a itself is already one marked common D neighbor with b.
For all others there are at most two such TT neighbors, so
    E−F <= 2q−d1.
If H21 then E4 and q<=2; cover forces q2,F0 and d0+d1=10, so
d1>=1 and cross cap <=3. If H20 then E5 and q<=3. For q2, cover
forces F0 and cross cap <=4. For q3, d0+d1=10, so h and a cover
all old owners and meet exactly at t (any other intersection
would contradict pseudo-light independence). With s=1, a has
no contact to b's old book B, so all B are true h-neighbors.
Only a-contact Q owners can have TT neighbors in B, at most one
each by the marked common-neighbor bound. Within Q, a-contact
owners cannot meet one another; the h-only owners cannot either.
Therefore E<=d1+d1(3−d1)<=4, contradiction. The last mixed
top-stock arithmetic is checked in MixedBookStock.mixed_top23_uninhabited.

## Ghost P22 with at least two old losses: only three support patterns

The new decorated census ghost22_pseudo_shapes.py keeps the actual
old Cp target if present; transfers validate a target-preserving
bijection in that case. A threshold c=0 includes either no Cp or
a ghost-target Cp; it receives no pseudo-light strengthening, so is
safe for both. It applies the proved independence rule for c=1.
This leaves 4,308 labeled candidates, mapping to 83 decorated
support patterns. All candidates with total old loss >=4 disappear
already at this step. Exactly 80 of the remaining patterns are
ruled out by positive RUP with the pseudo-light exchanges of size
at most six. Every Cp-present shape and every ghost-edge shape,
and all loss>=3, are covered. This leaves IDs 41,47,52 of
ghost22-pseudo-loss2-shapes.json, with exactly two old losses,
no Cp, and no ghost–ghost edge. In those three abstract supports,
the unmarked ghost h sees eight old owners in D; the sole missed old
u is saturated (its true D degree is 3 and it has a singleton).
The two old deficits are both one (each a true D degree of 2).

The three residuals are genuine limitations of the A/D-only method,
not merely SAT solver uncertainty. In each case a concrete assignment
satisfies ambient-degree caps on the A/D subset and EVERY possible
overfull clean support exchange among the 22 D + 11 A vertices.
An independent solver-free enumeration over every applicable owner
zone confirms it, with 1,584 zones per shape. The assignments need
not extend to an ambient graph, or even realize their selected
nonlone flags after all 16 large columns are attached.
Hence these are not counterexamples.

A structural hook for the true residual: if d_G(h)=12, the saturated
missed old u must share two ADJACENT large exterior columns with h.
Indeed N_G(h) is clean and already of size twelve; u could be added
except for a triangle, since its spoke to w and every large incidence
at u are nonlone. w misses all exterior columns, and u meets none
of the true D columns at h, so a triangle must use two shared large
columns. If d_G(h)=11, the occupancy debt is exactly one, it is all
at h, and every large column has support exactly three. Large-column
geometry is not included in the present three-pattern result.

Fresh solver-free exact verification of the final ghost branch:
  python ghost22_pseudo_shapes.py
  python compact_pseudo_bank.py
The compact proof payload uses backward-reachable initial clauses
and learned positive RUP additions, with all clauses reconstructed and
checked independently before acceptance. No solver is imported.

## Old h at P21: higher loss pruning

For the old-unmark case the previous bound leaves P=21 and total
loss at most 4. If loss=4, an old Cp target and H17 are forced.
The pseudo-light rule forbids all ghost–ghost support edges,
and h uses only Cp among old partners. Again there are six
double-hit and two singleton-hit marked olds. Three true TT
edges are required; the exact highest-loss census gives 24
labeled supports reducing to a single target-preserving shape.
It has a checked positive-RUP certificate under pseudo-light
clean exchanges, so loss 4 is impossible.

The old-unmark loss-3 census uses P=21 and H=17−c. Enumerate
the marked ghost graph up to its at most two edges (a fixed
edge or a fixed path when nonempty), all ghost contacts of
h, and the sorted ghost contact masks of the eight marked
olds. If c=1, require an old Cp target, once for each type
of equal contact masks before adding the TT edges. Enumerate
the remaining TT edges under the available degree caps:
3 minus ghost contacts at each marked old (the target's
extra incidence is spent on Cp), and 4 minus ghost contacts
minus c at h. Use the marked triangle, marked K2,3, mixed
book, and, only when c=1, pseudo-light independence cuts.
The case c=0 safely includes no Cp and Cp targeted to a
ghost, using only physical-support exchanges. This census
has 2,046 labeled candidates mapping by checked bijections
to 188 decorated shapes. All 188 support obstructions
are checked by positive RUP after backward trimming.
Consequently in the old-unmark multi-loss regime only
P21, total loss exactly 2 can remain. No claim is made
about the loss-2 old contact census or any P21 ghost case.

Exact replay:
  python old21_high_shapes.py
  python old21_high_replay.py
  python old21_all_shapes.py 3
  python old21_three_replay.py
