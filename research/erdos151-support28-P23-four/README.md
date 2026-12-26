# At most three ordinary common high neighbors of the degree-ten pair

This checkpoint is within the selected-minimal order-62 support-28
reduction for Erdős #151. In exceptional degree profile (9,9,10,10),
vertices 0,1 have degree nine and vertices 2,3 have degree ten. A high
edge has selected codegree four. Let P23 be the set of ordinary
vertices that are high neighbors of both 2 and 3. The existing
five-cycle removal proves that P23 has size at most four. This
checkpoint excludes size four, without excluding the degree profile.

Both exceptional parents of a nonempty P group are nonadjacent. At
each ordinary P23 member, its two high parents are independent and
exactly two neighboring low slots are shared by them. Consequently
the edges in P23 are precisely its reciprocal bridges, and this
induced graph is triangle-free with maximum degree two.

The complete protected degree-ten chart projection, independently
replayed by p4_atlas.py, shows that four high slots induce one,
two, or three edges. When a chart has five high slots they induce
a 5-cycle, so any four of them induce exactly three edges.

* **One or two bridges.** Each degree-ten parent then has exactly four
  high slots; P23 uses all four, so no other P group, Q endpoint,
  or high exceptional edge can use either parent. The only other
  possible P group is P01. P4remain.js enumerates all its possibilities
  and all eligible signed exception graphs with no high edge touching 2
  or 3. For reciprocal components with edges, the endpoint consequences
  of reciprocal-path.md are applied. An odd-order path on three vertices
  cannot have the same outside receiver at its endpoints; an even-order
  path on two vertices must have nonadjacent outside receivers. For
  the latter case distinctness also follows because both endpoints
  belong to the chart of either parent and are adjacent there:
  an external common receiver adjacent to both makes a triangle in
  that chart.
* **Three bridges.** The four vertices form P4. The previously verified
  P4 atlas obstruction (P4-PROOF.md) proves its only outside shared
  receiver is the same degree-nine exception at both endpoints and
  that D=3. Its exceptional incidences at the degree-ten parents are
  both high, or one is mid and the other high. In the latter case
  the degree-nine chart has only one high slot. P4only.js enumerates
  every signed configuration with such a degree-nine exception.

Both scripts inherit the signed packet bounds and typed completion
from the preceding reciprocal-bridge replay. Before storing a seed,
they require the known neighbors of each exception to inject into a
compatible protected link type, preserving signs and known adjacency
or nonadjacency. This is a necessary filter, not a replacement for
typed completion. Both packet orders give identical sets of labeled
seeds. Both completion modes have no cap/whole terminals and accept
the Fano positive control. The two Python roster audits independently
reconstruct exact degree-twin orbits to verify literal coverage.

No Lean claim is made. An exact selected-minimal candidate could still
have zero through three ordinary common high neighbors, and the
degree-profile and conjecture remain open.
