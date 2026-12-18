# Order 16, host 31: independent finite verification method

Goal: prove every tournament on 31 vertices contains every oriented tree of
order 16. This is a finite written/computational verification, not an
end-to-end Lean formalization or a historical priority claim. Proof status
is stated in AUDIT.log and replay receipts; a nonempty final open roster is
an unproved case, not a tournament counterexample.

## Analytic scope and branch caps

Outside the hard leaf window 7 through 13, the Dross–Havet few-leaf
bound ceil(3(n+ell)/2-2) is at most 31 for ell≤6. If ell=14, the two
internal vertices are adjacent; take the directed connecting edge as a
consecutive median core. All 14 pendant jobs are singletons, each with
attachment offset at most 1. A side with b jobs needs at most 2b external
vertices, so including the core uses at most 30 seats. For ell=15, the
underlying star is a bi-arborescence with cap n+ell−1=30 (mixed signs
allow one less). Tournament monotonicity permits extra seats.

The robust scan and adaptive replay deliberately do not use the recent
Mat bounds, any order-16 theorem, or historical numerical capacities
at orders 8–15. Branch caps are minima of the following independently
applicable results and actual recursive median-spine certificates.

* [Dross–Havet, On the unavoidability of oriented trees](https://arxiv.org/abs/1812.05167):
  their few-/many-leaf bounds ceil(3(n+ell)/2−2) and
  ceil((9n−5ell−9)/2), general ceil((42n−47)/16), and Corollary 14
  cap n+ell−2 for a mixed in/out bi-arborescence and n+ell−1 for pure.
  The code's monotone test checks that each branch at a candidate center
  is consistently directed, with its own entire orientation either
  toward or away from that center.
* [Havet–Thomassé, Oriented Hamiltonian Paths in Tournaments](https://www.sciencedirect.com/science/article/pii/S0095895699919457):
  path seat count n except for antidirected n=3,5,7, where n+1 suffices
  by selecting an n-subtournament not equal to the exceptional regular
  one, or by the usual n+1 path theorem. If every n-deletion of an
  (n+1)-tournament were regular, removing a vertex would change all
  other outdegrees by their distinct incidence bits; any fixed vertex
  would have constant incidence to every other vertex, incompatible
  with a tournament having this at every vertex for n+1≥3.
* [Céroi–Havet, Trees with three leaves are (n+1)-unavoidable](https://www.sciencedirect.com/science/article/pii/S0166218X03003664):
  for three leaves n≥5 cap n+1 (the exceptional pure three-leaf
  star at n=4 uses 6); for four leaves cap 2n−2. Stars and double
  stars are as above, so every order 3–7 tree has cap 2n−2;
  a singleton or oriented edge uses 1 or 2. The adaptive fallback
  also uses the standard mixed 3-leaf star cap five at n=4; one
  vertex of outdegree 2 or 3 exists in all tournaments of order5
  (otherwise scores lie in {0,1,4}, with at most one score4; this
  cannot sum to 10), and the resulting vertex accommodates the
  2/1 split or by reversal the 1/2 split. More directly, if no
  score2 or 3 then at most one vertex has score4, and the total
  is at most 4+4=8.

For a consecutive directed core path P in a median host order, a job
of size b and cap u attached at distance d from its lane endpoint
retains at least ceil((W+d)/2)−d compatible outside seats on a lane of
width W, before consuming earlier jobs. At cumulative order X
including that job, sufficient is W≥2X+2(u−b)+d−1. Sort offsets
2(u−b)+d nonincreasing; adjacent inversion exchange cannot improve
the maximum prefix demand, and the final prefix in each tie binds.
Recursively computed branch caps use strictly smaller trees. Accepted
recursive and top-level paths recompute partitions and inequalities
with a separately sorted literal verifier. A vertex in the selected
neighbor lane attaches correctly regardless of the root's image.

## Orientation pruning by a tree CSP

With topology-only branch caps from the same named bounds, at a
vertex v a width-one median center test depends solely on the local
mask of signs around v. A width-two directed-edge core test on uv
depends solely on the local masks at u and v; the sign of uv fixes the
order of the core, and all other jobs come from known unsigned cuts.
Every orientation that passes either test is certified. To enumerate
the orientations passing neither test anywhere, root the unsigned
tree at an arbitrary stored vertex. At each vertex the DP index is
its full local sign mask. If its width-one check succeeds, store zero.
Otherwise for each child sum over mutually consistent sign masks
failing their shared edge-core test, and multiply child counts. Thus
the DP is exact by independence of disjoint child subtrees. Walk that
same decision structure, skipping zero counts, to emit each surviving
orientation once. Fix the first stored edge's sign (incident to the
root), choosing one representative from each pair of global literal
reversals. The emitted count must be half the all-failure DP count.
The local tests are invariant under sign-preserving isomorphism and
globally swapping all directions and the two lane sides. Therefore no
entire failure class is lost by this filter or the first-edge rule.

Unsigned rooted child multisets generate all 19,320 size-16 topologies
after taking the invariant center key. The 15,434 topologies in the
leaf window are partitioned by canonical index modulo 32, and no orbit
can cross between two skeletons. For retained orientations, take the
smallest prefix-free signed code over the one or two underlying
centers and global reversal. Only one representative with this key is
tested. The remaining direct proof, on the emitted candidates, uses
size caps, analytic named bounds, signed refinements and recursive
median-spine checks. The reported 'total' per shard is *the post-CSP
candidate count*, never an estimate of the full universe. The full
independent Burnside/dissymmetry counters give 80,173,179 hard-window
reversal classes and 120,441,076 overall.

## Actual width-31 fallback and independent audit

Every direct proof miss is tried at actual host width 31, first using
adaptive central blocks of widths 3–6. For each fixed split L+h+R=31,
cover every exact ordered median model of width h. An independent
median-score check verifies model completeness. Each successful pattern
certifies its core injection and remaining actual branch components,
signed attachment arcs and exact feedback constraints with the known
core-neighbor counts subtracted. That computation is an actual local
host-31 replay, not downward use of a larger-host witness.

An independent Python audit computes a separate leaf census for all
unsigned topologies and oriented tree/reversal classes, checks exact
per-shard coverage envelopes and all file digests, checks the directed
trees and leaf counts, and constructs a separate rooted signed grammar
with diameter-based center detection to show all emitted residual
classes are unique across the entire scan. It independently computes
ordered median model counts by testing every permutation, and checks
all receipt keys, splits, exact h counts and open classes. Mathematical
trust boundaries are the cited branch bounds, median feedback
inequalities, invariant canonicalization, one-shot finite search
and verified replay. No end-to-end Lean claim follows.

## Priority and independent status

[Ahmet Tahir Mat, Computer-assisted verification of Sumner's conjecture
through order sixteen (Nov. 30, 2026)](https://doi.org/10.5281/zenodo.24663659)
claims the stronger optimal host-30 upper bound, with the same order-16
class census, using a different finite calculation. This independent
host-31 computation neither relies on that preprint nor claims to be a
new bound. Its intended use is as a separately replayable local premise
for work on larger oriented-tree families.
