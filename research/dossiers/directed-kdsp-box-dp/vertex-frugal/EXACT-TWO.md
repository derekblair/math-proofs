# Vertex-frugal forest frontier and a cyclic scheduling barrier

This strengthens the [forest-frontier algorithm](../forest-frontier/FOREST-FRONTIER.md)
for directed k-disjoint shortest paths with positive real arc weights,
on the same exact arithmetic model. Use the original shortest-path
supports D_i, not paths recomputed after changing terminals.

## Compress overlap by vertices, not pair incidences

Let M be the vertices in at least three supports. For each label pair
e={i,j}, let A_e be vertices in **exactly** the two supports D_i,D_j,
and define H_2 on pairs with A_e nonempty. The A_e are pairwise disjoint
and disjoint from M. On e put μ_e equal to the biggest A_e bucket of
the difference of original capped distance potentials π_i−π_j. Pick a
spanning forest T of H_2. The exact deterministic time bound is now

    (n+1)^k 2^B poly(n,k),
    B=|M| + sum_{e in T} μ_e + sum_{e in H_2 minus T} |A_e|.

Choose maximum spanning forest weights |A_e|−μ_e to minimize B.
This yields n^{O(k)} whenever B=O(k log n); the original full
overlap graph can even be complete. It is not an unrestricted
linear exponent claim.

Use a global used-vertex memory for G=M union all off-forest A_e.
Every token, regardless of its label, checks the global set before
consuming a vertex of G and inserts that vertex as it consumes it.
For a kept pair the frontier proof keeps exactly the already used
A_e vertices at the minimum live level of its two tokens. The
strict scheduling graph only uses T, so the same forest sink and
bipartition proof applies. The transition invariant and no-forgotten-
collision argument are otherwise unchanged, even for DONE and
equal levels. A private singleton vertex needs no collision memory.
If a collision is possible, its vertex is either globally marked
or belongs to exactly one kept pair, so the checks are complete.

Since the off-forest exact-two sets are disjoint, a single global
bit per vertex suffices. The state bound factors 2^|G| times at
most 2^μ_e for each forest bucket. The objective is additive after
partitioning vertices, which gives the maximum-weight forest
optimization. Unlike the coarser incidence formula, a common
vertex of many commodities contributes one bit, not one per
dropped pair. One may also drop the comparison constraint on
a kept edge when consuming a nonshared vertex for that edge:
the new minimum cannot decrease, and no shared usage is added.
This permits more schedules but is not needed for the bound.

## Actual complete-interaction example

Start with the older cyclic support star with m=k−1 leaves and
N≥2. Its center has distinct terminals s,t, a direct weight-four
route, and a unit-weight four-step network through low vertices
a_i, middle strands p_{i,1},...,p_{i,N}=b_i, and high vertices c_i.
The original leaf i has c_i→a_i weight 4N and N arcs of weight two
from a_i to b_i. Every leaf vertex is on a center shortest path.
Now add one new vertex z and arcs s→z→t of weight two each.
For every leaf add c_i→z and z→b_i of weight 3N each.
These give the same best distance 6N to the leaf's target.
A route through another strand still needs a 4N return, and jumping
via z to a foreign b incurs 6N already with a distinct target.
The original leaves' routes remain available. No arc into a
private source or out of t is added.

Every support now contains z; the original label-overlap graph is
complete. Exactly-two supports remain the old star, with distinct
pair levels at all those vertices. Thus B=m+1. The preceding
pair-incidence forest formula has value m+binom(m,2), because
all leaf/leaf pair overlaps consist of z and can save nothing.
This separates the two certified bounds on the same actual input;
it is not a lower bound on actual runtime. The old large SCC and
pairwise incompatible leaf group property persist; the central
direct route and original leaf routes give a disjoint witness.
As before this compares original-support parameters and does not
rule out witness-specific acceleration.

## A strict cycle can deadlock the comparison schedule

The forest condition in the scheduling proof cannot just be
replaced by bipartiteness. For any even k≥4, create shared
vertices w_i indexed modulo k, with private pair endpoints
s_i,t_i. Label i should share its outgoing w_i and incoming
w_{i−1}, where “outgoing” is from the perspective of the
potential blocking cycle, not the directed graph arcs.
Take the following positive integer arcs, no others:

- Even i: s_i→w_i (1), w_i→w_{i−1} (3), w_{i−1}→t_i (1),
  w_i→t_i (4), and the dead-end-for-label-i shortcut
  s_i→w_{i+1} (2).
- Odd i: s_i→w_{i−1} (1), w_{i−1}→w_i (3), w_i→t_i (1),
  and s_i→w_i (4).

The support of each pair is exactly its two routes of length
five, via both shared vertices or via just w_i. Every used
shared vertex has the two consecutive label incidences,
so H and H_2 are the k-cycle and μ_e=1. Choosing the
bypass route for every label gives vertex-disjoint paths.

Process even labels forward and odd labels backward. Each
oriented witness is forced to encounter w_i as its first
shared vertex, regardless of its bypass choice. On the edge
from i to j=i+1, in the signed coordinate
δ=π_even−π_odd, w_i has level zero. If i is even, the position
w_j has level −2 because of the shortcut; the oriented starting
vertex t_j has the same level −2. If i is odd, w_j has level
−4 (it is an unreachable low vertex from s_i) and the oriented
start s_j has level −5. Thus once at w_i a token is blocked by
its successor, even if the successor has not yet left its
private oriented starting terminal. No first shared vertex
can be consumed. Removing one kept edge and using history
takes care of the obstruction. The example has a DAG support
union, so it is a barrier to this scheduling extension, not
a hardness result for directed k-DSP.

## Replays

frugal_check.py tests exact positive integer supports against
brute force on small examples and the hub extension at increasing
sizes. cycle_barrier.py checks actual support equality, level
inequalities, and YES outcomes on bounded instances. ExactTwoBudget.lean
checks disjoint strata, the savings identity, and the global
history test. All are component checks, not a full Lean model
or proof about continuous numeric implementations.
