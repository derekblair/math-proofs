# Support 28, surplus four: the exceptional degree triple (9,9,10) is excluded

In the K4-free order-62 branch with ambient maximum degree at most twelve and no
13-set avoiding ambient triangles and ambient lone edges, let F be a selected
edge-minimal triangle-Ramsey core with 28 active vertices. It cannot have three
exceptional vertices of F-degrees 9,9,10 and all other active vertices of
F-degree eight. Other support-28 degree rosters, order 62 as a whole, and Erdős
#151 are not resolved here. No Lean result.

## Transfer inputs

Use the [support-28 R54 local reduction](../erdos151-order62-support28-surplus-bound/PROOF.md)
and the scalar/precoloring enumeration from the [support-28 replay](../erdos151-support28-surplus-two/PROOF.md).
At surplus four, the ordinary and exceptional chart envelopes have 7,53,567
types, respectively. As in the [protected-wing reduction](../erdos151-support29-independent-three/PROOF.md#exact-local-threshold-and-ordinary-low-slots),
a pair of high slots at a center of F-degree f cannot share 13−f link neighbors.
This uses only ambient saturation of high edges (codegree four), R47, and
minimum F-degree eight, not the active support size. The remaining exceptional
chart counts are 49/384. Both exceptional low-witness pair multiplicities are at
most two; the two *nonhigh* parent slots at degree ten can now have multiplicity
two, so the stronger support-29 assertion is **not** imported. High/low witness
pairs at either degree have multiplicity at most one. The high caps are 3/5;
every degree-nine chart with three high slots induces at most one edge among
them. The seven ordinary charts are the same literal rows as before.

The [three-exception bridge obstruction](../erdos151-three-exception-bridge/README.md)
already states its support-independent form. The parent-group cap two in the
[no-internal-high proof](../erdos151-support29-no-internal-high/PROOF.md#local-controls-and-the-reciprocal-bridge-cap)
also transfers: its proof uses only one degree-nine parent, the bound of one
edge on three high slots, the protected-chart high caps, the general (not
both-nonhigh) witness multiplicity two, and the ordinary reciprocal bridge rows.
These are the assertions tested here. Ordinary links have the same sent-bridge,
parity, nonadjacency, twin, two-low cross-matching, and four-/six-low properties.
Seymour’s counting inequality and the book-degree-three contradiction are
the same imported inputs as in the older proofs.

## Case coverage and the changed endpoints

The [support-28 exception configurations](../erdos151-support28-surplus-four-exception-configurations/PROOF.md)
already exclude the independent and triangular exceptional graphs. There are
only two remaining induced graphs: one edge and a two-edge path. A low, middle,
or high edge has F-codegree 2,3, or 4, respectively.

* **No internal high edge.** Use the [written bridge case analysis](../erdos151-support29-no-internal-high/PROOF.md),
  with the following replacement in its path section. If the exceptional graph
  is A–B–C with no high edge, reciprocal bridges force two adjacent members p,q
  of the single possible parent group P_AC. The proof needs to rule out both
  outgoing exits to B. If they both land there, A,B,p,q span a K4: AB and pq
  are present, A sees p,q by their high parents, and B sees p,q by the exits.
  Thus at least one receiver is ordinary, as needed. No assumption of
  both-nonhigh witness multiplicity one is required. The remaining path and
  single-edge case analysis uses the general multiplicity, high caps and
  ordinary rows above; the one-edge case cannot have an exceptional exit
  recipient since C is isolated. In particular its low/high ledgers and all
  patch arguments are independent of the number of other ordinary vertices.
* **One exceptional edge, high.** Use the [written sole-high case analysis](../erdos151-support29-single-high-analytic/PROOF.md),
  which uses the same ordinary rows, the same exceptional high caps, and the
  exact degree-nine h2/l1 nonadjacency fact (five rows here). It reduces to
  exactly the old five-low ledger: A,B have degree nine, C has degree ten,
  AB is the only exceptional edge, and the four other highs and five lows
  are as in the [five-low seed coverage proof](../erdos151-one-high-five-low-terminal/PROOF.md).
  In the enlarged atlases the endpoint counts are still 1/2/5 for the marked
  degree-nine three-high, degree-nine one-high and degree-ten adjacent
  two-high charts. Fresh signed gluing gives eight C templates and 40 seeds.
  The replay checks these against **all** the new local atlas rows of the
  required degrees/codegrees. Two fail an upper codegree test, 24 a deficient
  completed book, and 14 a local injection test. Fano flag positive controls
  remain feasible. This argument detects contradictions before exposing more
  than the same 18 labels and does not assume anything about support 29.
* **Path with one high edge.** Label AB high. When BC is low, the [old analytic
  reduction](../erdos151-support29-exception-path-one-high/PROOF.md) uses the
  asserted high/low witness pair multiplicity one at B and reduces to the
  analogue of its Wagner completion problem. The new charts enlarge the
  interface: eight marked central rows, 768 fixed interfaces, 30,432 compatible
  overlap joins, 8,768 passing local Wagner tests, and 198 literal tri-state
  isomorphism types of orders 19–21. Endpoint overlaps are not assumed disjoint
  beyond the forced common sets. Close the fixed exceptional stars and try
  every compatible Wagner link at each remaining ordinary vertex, including
  every already introduced eligible vertex or one fresh label in each open
  slot. The new target is 28; connectedness follows from edge-minimality.
  The two recursion modes (optional common-book propagation on/off) take
  34,721/49,146 nodes, reach at most order 25, and have zero completed graphs
  and zero size-cap events. When BC is middle, Section 3 of the same written
  proof uses no finite graph completion and remains valid: the replay checks
  the unique marked degree-nine chart, the ordinary matching witness test
  and the exclusive-slot K2,2 used in its terminal.
* **Path with two high edges.** The [written high/high proof](../erdos151-support29-exception-path-high-high/PROOF.md)
  relies on the same degree-nine at-most-one-edge high-slot property and the
  identical ordinary slot claims and arithmetic capacities. Its use of the
  high/middle one-spare argument assumes only the stated path adjacency and
  remains valid here. The new replay checks the 15 numerical profiles and
  exact endpoint/ordinary witness rows. None of those deductions uses the
  total active support.

Together these cases close precisely this roster. The named older proofs are
used for the written case analyses, not for their narrower finite atlases or
old completion certificates. The two changed finite terminals are regenerated
here, and the no-internal-high path uses the explicit new K4 step above.

## Replay

Run `bash replay.sh` in this directory. It regenerates the three support-28
atlases with the sibling source checker and verifies their hashes before
running all local and terminal controls. `PRIOR_DIR` can override that sibling
location. The result is a written/computational exclusion, not end-to-end Lean.
