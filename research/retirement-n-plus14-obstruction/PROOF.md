# Three extra wraps do not pass the first width step below thirds

The model is the same static finite acyclic unary-wrap retirement
graph: each destination has at most one incoming free edge; every
other arc is one charged immutable unary record. Each slot has a
unique designated canonical terminal. Quiescent seeds must together
derive exactly the live slots under all independent retirements.
Arbitrary depth, helper vertices, and history-dependent aliases
are allowed. The trusted clean window, authenticated nonsecret
metadata, atomic erasure, no rollback/issuer, and object-key-only
API are unchanged. No KEM or production security claim is made.

**Theorem.** For n divisible by 3 with n>=12, at most n+14 records
cannot attain peak n/3-1. Thus reducing peak below n/3 requires
at least n+15. This is a lower bound, not a claim of an exact
crossover beyond n, where separate three-/four-slot blocks give
an upper bound of n+30: replace four triples by three fours,
which replaces 12 records by 42 and saves one protected word.

Use the singleton convergence and independent-cut lemmas from
the prior exact linear-width packet, whose archive SHA-256 is
c04f7d7cd7699aaca9106411a45c4044155a8cf2ffa13479d7b563423dc1ad48
and manifest SHA-256 is
54539f23d9c831d0cb01b9c3ed7357ae0a89a04c37bda2e9cfdcfbacf1336e84.
The exact clauses restated below are sufficient; source hashes
are not additional mathematical assumptions.

## Pair rigidity with at most two records of slack

Write s=n/3-1, so n=3s+3 and s>=3. Let H be the finite clutter
of inclusion-minimal nonsingleton actual full capabilities, one
member per distinct capability, and choose one representative
pair per member. Collapsing repeated pairs yields a graph G.
Then alpha(G)<=s: if some independent set larger than s is the
live set, no usable seed has nonsingleton capability. Also, if
d_x is the number of H members containing x, at least
sum_x max(0,d_x-1) paid arcs occur in the actual graph. Indeed,
select an in-tree to x from one vertex of each containing H
by fixing one outgoing successor per vertex. Its source roots
are incomparable. Each merge is fed from distinct H roots and
so has full capability exactly {x}, by minimality. Charge exactly
indeg-1 incoming paid arcs at each such merge (possible because
at most one edge is free). This charges distinct destinations
for different x, and gives exactly d_x-1 charges for this tree.

In particular, if G has e edges and a=|H|, then

    actual paid >= sum_H |H| - n >= 2e-n.

The complement form of Turán's theorem says the minimum e for
alpha(G)<=s is achieved uniquely by a disjoint union of s cliques
as balanced as possible. Here e_min=n+6, achieved by three K4
and s-3 K3. Thus if w<=n+14, only e=e_min or e_min+1 is possible.
When e=e_min+1=n+7 all inequalities are tight, forcing a=e
and every H a pair.

When e=e_min, suppose some H has size at least three. If a>=e+1
then sum_H |H| >= 2e+3, beyond the two records of slack. So
a=e and every chosen representative is distinct. Change the pair
for the larger H to any different pair inside it. The former edge
is lost, since no other H used it. The new pair either duplicates
a retained edge (giving e<e_min, impossible), or produces another
graph of e_min edges. The latter would be a different cluster
graph differing by one edge removal and one edge addition. It is
impossible because the endpoints of the removed edge were in a
clique of size at least three and remain connected through another
vertex; adding one different edge cannot make that connected
component a clique without restoring the missing edge. This proves
that H consists only of exact pairs in either case.

## Blocking spare arcs preserves the pair-union structure

For the fixed graph G=H, choose the per-slot in-trees again and
charge exactly the above minimum number of arcs at merges. Call
any paid arc not charged a spare. There are at most w-(2e-n)
spares, so at most two if e=e_min and none if e=e_min+1. Retire
an anchor slot in the destination capability of each spare arc
whose destination capability is nonempty. Repetitions are allowed;
let A be the set of chosen anchors. Empty-capability arcs do not
lie on a route to any slot.

In any chosen x-in-tree, remove its paid arcs. Each free component
is a directed path because in the in-tree outdegree is at most
one and the free indegree is at most one. Its top is either a
chosen source root of a pair containing x, OR the destination of
an uncharged paid arc: if not a source, all d>=1 incoming in-tree
arcs to that top are paid, and exactly d-1 were charged at that
merge (zero if d=1). In the latter case its full capability
meets the anchor set A. Also every such top is below an exact
pair root, so its full capability has size at most two. This
argument allows the same spare arc on several chosen in-trees.
It does not presume that any selected tree remains saturated
after retiring a slot.

Consider an admissible seed v having at least three live slots in
its full capability, and let x be any slot it can reach with
d_x>0. Follow a path to x. If the path has a paid arc, the first
one cannot be a spare, because a reachable spare destination with
nonempty capability reaches an anchor. Its source therefore lies
in the chosen x-in-tree: it was charged only at a merge of singleton
capability {x}. If the path is free, consider canonical x itself,
also in that in-tree, instead of the source. In each case the
considered vertex has two free ancestors: v and the top of its
in-tree free component. Free ancestors are totally ordered
under free reachability. A top which is a spare destination
cannot be a free descendant of v (v avoids all anchors), or a
free ancestor of v (its capability has size at most two).
Consequently the top is one of the chosen pair roots containing
x, and v is its free ancestor (the opposite relation also bounds
v's capability by two).

In our uses every live slot has d_x>0. Thus outside the anchors
every usable seed of size at least three has capability equal to
the union of its free-descendant chosen pair root labels. A size
two capability is already one edge of G. The set of chosen pair
roots accessible from v by free paths is a laminar marker set:
an intersection makes both vertices free ancestors of the same
root and hence comparable. None of this adds an online promise;
the argument only needs the safe cut created by a valid schedule.

## A sharp enough near-Turán graph fact

For s>=3, if G has n=3s+3, alpha(G)<=s and e(G)<=n+7, then G
has an isolated K4 component and alpha(G)=s. In the e_min case
three such cliques already follow from Turán. Here is a direct
argument for the more general bound.

Repeatedly remove isolated K3 components. Each removal decreases
s by one and both n and e by three, preserving the inequalities
and n=3s+3. Write N,S for the residual parameters. S<=1 is
impossible: if S=1, N=6 and G=K6 has 15>N+7 edges; if S=0 it
has nonempty vertex set and positive independence. If S=2,
N=9 and the minimum e is 16=N+7, attained only by isolated
K4+K5, as desired. Take S>=3 below.

For any vertex v, G-N[v] has independence at most S-1. A useful
unconditional numerical lower bound on the number of edges in an
N'-vertex graph with independence <=S-1 is 3N'-6(S-1), with
equality requiring a disjoint union of S-1 cliques of sizes 3
or 4. Indeed the Turán minimizer has S-1 balanced clique sizes b
(allow zero if necessary); binom(b,2)>=3b-6 for every integer b,
with equality exactly at b=3,4. Thus deleting closed neighborhoods
of sizes 1,2,3,4 respectively leaves at least N+9,N+6,N+3,N
edges. A minimum-degree vertex is now handled as follows.

* Degree zero contradicts e<=N+7 immediately.
* Degree one removes at most one edge. Since at least one is
  removed, the two deleted vertices form an isolated K2; the
  remainder is exact Turán with four K4 and any remaining K3.
* Degree two: if the two neighbors are adjacent, deleting the
  triple removes at least four edges (isolated K3 were peeled);
  if not adjacent, their minimum degrees two give at least
  four edges removed. Thus exactly four are removed. The
  remaining graph has exactly three K4 and otherwise K3, with
  at most two cross edges back to the deleted vertices. At least
  one remaining K4 is still isolated in the original graph.
* Minimum degree at least three gives 3N<=2(N+7), hence N<=14
  and N=12 since S>=3. A degree-three vertex exists by average
  degree <4. Its closed 4-neighborhood removes at most seven
  edges. Since degrees there sum to at least twelve, the
  neighborhood induces either K4 or K4 minus one edge. In the
  latter case exactly two outward incidences exist and the
  remainder is precisely two K4. The nonadjacent missing-edge
  endpoints, plus one vertex in each of the two outside K4
  avoiding their (at most two total) outside neighbors, form an
  independent set of size four, contradiction. If the neighborhood
  is K4 it is either isolated or has exactly one cross edge.
  In the second case the exact remainder is two K4, one of which
  stays isolated.

Finally alpha(G)>=n^2/(n+2e) by the local-minimum bound and
Cauchy--Schwarz, so alpha(G)>=n^2/(3n+14)>s-1 (multiply through:
n^2>(n/3-2)(3n+14) follows from positive 4n/3+28). This establishes
the fact, including ability to choose s-1 independent exterior
vertices outside an isolated K4.

## Final cut

If G is exact Turán, choose a K4 clique Q avoiding the at most
two anchors; three K4 components are present. Choose one
representative from every other clique, avoiding the anchors,
possible as each has size >=3. If G has one edge extra, no
anchors are needed. Use the isolated K4 just proved and an
independent exterior set of size s-1. In both cases every graph
edge contained in a live set consisting of that exterior set
plus any triple T in Q lies inside Q. By the anchored pair-union
property, every exterior vertex requires its own separate
singleton seed. If peak s were achievable, one more seed
would have to cover T exactly, separately for all four triples.

For each of these four seed witnesses, its set of free-descendant
pair roots is contained in the three pairs of its own triple,
and includes at least two markers. Distinct triple sets have
at most one possible pair marker in common. Their marker sets
are laminar, so they must be disjoint (a nonempty intersection
would imply nesting, which requires at least two markers in
common). This would require eight distinct pair roots in a K4,
which has six. Contradiction.

Primary graph context: Turán's extremal theorem, including its
usual equality case; see the original citation and modern proof in
[Roberts and Scott, Stability results for graphs with a critical edge](https://arxiv.org/abs/1610.08389).
The proof uses the exact equality case, not any approximate
stability theorem. Replay with
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
