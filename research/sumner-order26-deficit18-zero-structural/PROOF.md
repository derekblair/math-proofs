# Actual n26 D18 zero: two reserve and signed two-path extensions

The starting proof with explicit actual-width8 denominator is
STRUCTURAL-295M-PROOF.md (its archive hash c356d689576bf78444195c75642fec22e04ba8facecbd2ec9589cb858432f035).
This packet closes 88,568,961 more disjoint weighted rooted
literals, leaving 206,500,063, not reversal classes. It is not a
claim of all n26, all D18, an actual counterexample, or Lean.

The torso is the oriented 18-tree after removing p's eight incoming
leaves. In 1+15, p has three forced successors (q plus two reserves);
so p ambient indegree≥22 gives at least 22−14≥8 unused
predecessors after seating the torso. In sole16 p has q and one
reserve, so ambient indegree≥23 gives at least 23−15≥8. Extra
host arcs do not invalidate these counts. H_a denotes ambient
indegree≥a and A=H_32 denotes vertices with ambient outdegree≤16.
Terms inward, outward and original nonroot leaf are the
actual orientation and degree-one status in the big rooted
B15/B16 branch (with that branch's root q excluded).

Two small scaffold facts: every T4 contains p→q→r,p→z
as proven in the 295m packet. Every T6 contains p→q→r,
p→z1,p→z2, with five distinct vertices. Choose max-out p.
If max≥4, choose q→r among its successors and two distinct other
successors as reserves. If max=3, its three successors O must
have some q pointing to a vertex r among p's two predecessors,
else either predecessor beats p and all three O, contradiction.
Choose the remaining two O as reserves. These constructions never
identify r with a reserve. They apply to arbitrary induced high
sets of size at least 4 or 6 respectively.

## 1+15 with q-in-only: two outward originally suffice

If |H_29|≥6 choose p within it with three induced successors
(reserves z1,z2 plus q). q has at least 29−3=26 fresh
predecessors for its inward mass14, cap sum≤26.
Otherwise |A|≤5. If |A|≥2, there are at least three outside
vertices of score≥22: for Q=49−|A|≥44, outside score sum≥choose(Q,2)
and max≤31, so at least ceil((choose(Q,2)−21Q)/10)≥3 such.
If any such outside p points to an A q, then p has≥17
ambient outs and can reserve two other positions. Otherwise
every A vertex beats all those high outside, so an arbitrary
internal arc p→q in A gives p three distinct reserves of
outdegree at least three, with q excluded from the two actual
reserves. In both cases q≥32 and its whole q-in forest fits.

For |A|≤1, original maximum indegree m≤25 is handled by the
full degree peeling theorem in PROOF-H7.md (as part of the
pinned exact width8 predecessor). Otherwise find p≥22,q≥26,
p→q with two other p successors. If |H_26|≥6 do this inside it by
average outscore. Else choose a maximum q m≥26 and set b=|H_22|.
Then 1176≤21·49+4b+5(m−25), so q has at least
ceil((76−m)/4)≥7 H_22 predecessors after subtracting itself
and its at most 48−m successors. At most five vertices of
the whole host can have outdegree≤2, so choose p with two
other successors as reserves. Trim any two outward original
nonroot leaves in the q-in jobs (not their attachment roots).
The q-in mass14 becomes12, whose summed cap≤22. Excluding
p,z1,z2 and A from q's predecessors leaves at least
26−3−1=22 good-out seats. Place the jobs there, restore
the trimmed leaves from their retained parents of ambient
outdegree≥17 (at most16 competitors), then p's inleaves.

## 1+15 with exactly one q-out singleton x: three outward suffice

If |H_27|≥6, the T6 fork p→q→x, p→z1,z2 is available, so
q's scores leave ≥24 predecessors for all its inward mass13.
Otherwise |A|≤5. If |A|≥3, there are again ≥3 eligible outside
p of score≥22 with out≥17. If any such p points to an
ambient nonsink q in A, choose x a q successor and z1,z2
distinct from q,x among p's successors. If not, all nonsink
A vertices beat all of those outside. A has at least two
nonsinks because there is at most one terminal sink. Choose
any internal arc p→q between two nonsinks; p has q plus
at least three outside successors, so it can again reserve two
positions besides q,x. In either case q≥32 and full inward
mass13 fits after excluding p,z1,z2 (x is its successor).

For |A|≤2 we seek the same preliminary p≥22,q≥26 fork.
If |H_26|≥6 use the actual T6 proof. If no terminal, m≤25
is the previous full peel; else with m≤47 the preceding
H_22 bound gives at least ceil((76−m)/4)≥8 p candidates.
At most seven have ambient outdegree≤3, so one p has≥4
outs, allowing distinct q,x,z1,z2 with q→x and p→q,z1,z2.
If terminal, remove it for working score counting (Q48).
When working m≥26, at most four working vertices exceed25;
1128≤21·48+4b+4(m−25) with b=# working indeg≥22 yields at
least b+m−48≥7 eligible q predecessors. At most six working
vertices have ambient outdegree≤3 (one of the overall bound
seven is the removed terminal). Choose p with≥4 outs,
take terminal as x, then choose z1,z2 distinct from q,x.
For working m25, b≥30, so a maximum q has an eligible p
predecessor (47−25=22 out in the working set, leaving ≥7
such predecessors). Take terminal as x, p has≥23 ambient
out and can reserve two distinct from q,x. q has≥22 fresh
working predecessors after excluding p,z1,z2, and all are
good-out. Working m24 is handled by the earlier full
working-order48 peeling in PROOF-H7.md. Terminal x never
consumes a q predecessor seat.

Now trim two original outward nonroot leaves other than x
from the q-in jobs (whose roots are not such leaves). Their
mass13 becomes11, cap sum≤21. In q≥26 case after excluding
p,z1,z2 and at most two A there are at least21 good-out
predecessors; the working m25 case gives at least22.
Place jobs and restore the two targeted leaves at parents
of ambient out≥17, then the original eight p-inleaves.

## Signed initial two-path p→q→r, with terminal r a sink

Let t be the count of p's reserves, 1 in sole16 or 2 in
1+15. q has only the one outward child r within the
original big B16/B15 (no hidden incoming extras, since
that child has order15/14). All r's remaining neighbors are
inward and r's job forest has mass15−t. At least three
outward original nonroot leaves of the big branch now
suffice; they are in r's inward jobs and never their roots.

If |H_(30−t)|≥2t+2, use the appropriate T4/T6 fork from
above on that high set, thus choosing p and r high enough.
The r-predecessor pool loses at most 2+t positions
(p,q,reserves), leaving at least (30−t)−(2+t)=28−2t.
Its whole inward mass15−t fits in that many (single B14/26
or B13/24, or sum of at least two proper jobs).

Otherwise |A|≤2t+1. If |A|≥3, there are ≥3 outside eligible
p of indegree at least 24−t (sum inside 46 ≥1035 for t=1,
max outside≤31; or the above Q≥44 H22 estimate for t=2).
If some such p points to an A q having an A successor r,
take that p→q→r, and choose t distinct reserves in p's
at least17 successors other than q,r. Otherwise each A
vertex with internal successor beats all those outside
eligible vertices. Choose a directed two-path p→q→r
inside A (every T3 has one). Its p beats q plus at least
three outside eligible vertices, so it has ≥4 ambient
successors and can reserve t distinct slots other than q,r.
In every |A|≥3 construction r≥32, so the whole r-in forest fits.

For |A|≤2 and ambient m≥26 choose p high, r≥26 and the same
scaffold. If |H_26|≥2t+2 use T4/T6. Otherwise choose max r.
For t=1, the earlier H23 count yields at least nine
H23 predecessors; for t=2, the H22 count yields at least
seven. In the corresponding predecessor subtournament
one p has ≥t+1 successors (by average), choose q and t
reserves among them. Since q also points into r, the full
scaffold holds and r is distinct from all these. Ambient
m≤25 is already the complete prior zero-peel case.

Trim three original outward nonroot leaves within the r-in
forest. Then remaining mass is 12−t, whose summed cap is
≤21 for t=1 or ≤18 for t=2. The r pool, after up to
2+t occupied positions and up to two A exclusions, has
at least 22−t good-out predecessors. All selected branch
roots point to r and every trimmed parent is retained
with ambient outdegree≥17. Restore each of the three
leaves regardless of earlier repairs (at most 16 competing
occupied torso vertices). The explicit p-predecessor
margins in the introduction add its eight inleaves.

## Exact disjoint accounting

The joint signed projection uses I inward and l−I outward
original nonroot leaves, with l the attached original leaf
count of the entire big rooted branch. For q-in/out-single
cases omit earlier signed/internal-source or finite queue
accepts by their exact joint type counts; omit any whole
row already accepted by the new beta stage. This yields
new 1+15 gains 15,476,230 (q-in) and 3,275,461 (q-one-out),
total 18,751,691. The already proven sole16 q cases
reproduce exactly their prior 291,330,390 gain.

The two-path terminal condition uses different visible
shapes (a singleton outward child of full proper order
14/15, not a q-outleaf singleton). Thus it is disjoint
from the previous q predicates, and the row-level beta
and signed earlier source/trim overlaps are independently
subtracted in the exact typed DP. New gains 3,892,173
(1+15) and 65,925,097 (sole16). The actual width8 residual
is now 206,500,063 rooted literals: 9,169,973 of 1+15
and 197,330,090 of sole16. These numbers are not
orientation isomorphism counts or an unrestricted theorem.
