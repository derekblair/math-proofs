# Eight of ten pentagonal types are jointly dischargeable in the third core

Assume the original cubic polyhedral projective graph has no simple cycle
of length 4, 8, 16, 32, or 64. Use the previous three-contraction
third core, the independence of all its quads, the six port intervals
and the exact no-three-small-neighbors result for A quadrilaterals
(with the extra-chord case once nonfacial dual triangles are essential).
Write 0,1,2,3,4,5 for the port intervals
[0,0], [1,2], [2,6], [3,6], [3,14], [5,14], respectively.
In order, its ten possible pentagon tag multisets are
   P0=00000 P1=00001 P2=00013 P3=00112 P4=00113
   P5=01111 P6=03333 P7=11111 P8=12333 P9=13333.
The claim is that the third core of a no-power counterexample must
have a pentagon of type P0 or P1.

Use the following payment rules (total donation into each charged
pentagon is one):
* Pay P2/P3/P4 one half across each of the two edges incident to its
  unique supermark (tag 2 or 3).
* Pay P5 one third across each of its three 11 edges (there are exactly
  three since its cyclic boundary has one 0 and four 1s).
* Pay P6/P7/P8/P9 one fifth across every edge.
* As before, pay each B quadrilateral one half from each neighbor.
  Initially pay only CLEAN A quadrilaterals one unit from each of
  ANY two neighbors of degree at least eight. The previously sealed
  three-neighbor lemma supplies those two neighbors.

The check for a recipient and a donor F across one edge is exact on
port multisets: consume the two paired endpoint tags, compose the
route at each shared vertex, and test the simple union boundary.
At O/M the tags stay O/M; two short S or E compose to long, one
short and one long compose to short, and two long cannot be adjacent
at that vertex. In particular every P2/P3/P4 donor has length >=8,
every P5 donor length >=9, every P7 donor length >=7, and each
P6/P8/P9 donor length >=8. The only pairwise adjacencies among
paid targets that survive the same exact checks are:
 P2--P4 and P3--P4 along 00; P4--P4 along 00 or 01;
 and A--P2 and A--P5 along 01.
The table is relaxed, not a claim all listed pairs are realizable.

## All donor budgets hold

Degree six pays nothing. Degree seven pays B and P7 only. The
exact disjoint-attachment bound gives 1/2; these targets are mutually
nonadjacent. For degrees eight through eleven use the following
integer checks, with 30 units representing one Euler charge.

First put A, B and P6--P9 into a normal group; its members are
pairwise nonadjacent, hence vertex-disjoint. At a donor their
attachment edges have disjoint endpoints. The star formed by
the donor and any subset is a disk and gives a simple boundary.
Consequently each subset's exact interval must avoid the
forbidden lengths. Exhaust all tag resource multisets and
all subsets. The normal maxima at degrees 8,9,10 are 2,3,3.
P5 attachments are also mutually vertex-disjoint, though not
independent from A. For donors with an eligible P5 edge we may
overcount by separately maximizing the two groups on the same
donor face tag. The summed numerator bounds for degrees 8,9,10,11
are: none eligible at 8, then 25,100,130.
These are within 30*(d-6). For degree 11 and normal targets only,
independence gives floor(11/2)=5 as usual.

Add P2/P3/P4. Their paid attachments consume distinct S endpoints
of the donor: if two shared one, they would share a primal vertex,
hence an edge through that S, contrary to their allowed adjacency
edges, which only use O/M. Thus a further overcount is one half
times the number of donor S occurrences of eligible type,
independent of the two preceding subgroup maxima. This gives
only six potentially over-budget donor face tags. The final check
takes each such tag and enumerates every cyclic word, up to
rotation and reflection, every subset of occupied edges and
every eligible recipient tag and endpoint route. Adjacent
attachments must have an allowed recipient pair and consistent
remaining sectors at their common F vertex. For every subset of
recipient types whose members cannot be adjacent according to
the table, their attachments are independent and their union
with F is a disk, so its boundary interval is checked exactly.
For subsets that could have an extra edge, the script does not
assume a simple disk boundary and does not use this cut.
All six over-budget cases have zero surviving states. These
tests only remove necessary impossibilities and thus bound
every possible actual arrangement.

For degrees d>=12, consider consecutive paid-neighbor positions
around F. The cyclic sequence cannot contain a run of three.
A P2/P3/P4 target uses an S at one end of its attachment,
and no paid target can meet it through that S endpoint.
A P5 target receives across 11 and can have a paid adjacency
only to A, across 01. There is at most one 01 edge consecutive
to such a 11 edge in a pentagon with one 0. An A can have a
paid-target adjacency only across 01, and every A attachment
edge has only one consecutive 01 edge (its two 00 and two 01
edges occur as two consecutive pairs). All other targets are
independent from all paid targets. Thus paid runs are singletons
or pairs. A singleton costs at most one, a pair at most 3/2,
and each run needs a following unoccupied slot. The outflow
is at most d/2 <= d-6.

## Euler contradiction if P0, P1 are absent

Assume all pentagons are among P2--P9. Then after the first
payment every clean face has nonpositive charge by the donor
bounds and recipient rules; the only possible positive charges
are dirty A quadrilaterals. To eliminate contractible
nonfacial dual triangles, use an innermost such triangular disk.
Every interior face vertex is clean, its raw 6-d charge sum
is the number of boundary-to-interior edges, and that number
is positive. All three boundary members are dirty; none receives
a unit transfer as a clean A. The other payments are all at
most one half per edge, so the final interior charge is strictly
positive, a contradiction. Thus the extra-chord A lemma
applies to every dirty A too, supplying two large donors for
each. Pay every A by the same rule. The capacities, which
never assumed donor or recipient cleanliness, remain valid.
All final charges are nonpositive, contrary to Euler total +6.

Therefore at least one P0 or P1 must remain. This is not an
elimination of either of those types or of the full conjecture.
The exact local scripts replay with sh replay.sh and ordinary
Python assertions enabled; compare stdout to EXACT.log.
