# No three ordinary common high neighbors in the degree-ten pair

In the selected-minimal order-62 support-28 reduction for Erdős #151,
take exceptional degree profile (9,9,10,10). Let P23 be the ordinary
common high neighbors of the two degree-ten exceptions, where high
means selected codegree four. The prior checkpoints exclude size at
least four, a size-three independent set, and a size-three group
inducing exactly one edge. Three vertices cannot induce a triangle
in a K4-free graph when they share a parent. For the size-three path
only, the prior total bridge bound D<=3 and third-bridge exclusion
leave exactly D=2. This packet excludes that last case; together the
packets prove |P23|<=2. The degree profile and Erdős #151 remain open.

For the remaining path, its two distinct exterior receivers are
assigned explicitly. The ordinary link forces only the parents as
neighbors of any outside common low receiver's slot. The two
completion modes are applied to every signed nonadjacent
exception configuration, independently reconstructed by audit.py.

The base code applies the previously established packet and typed
completion rules to |P23|=3,d23=2,D=2. For the largest signed cases,
the code variants add these necessary checks:

* **fast3:** After the exact low budget has been assigned, every
  known signed neighbor injected into a protected chart must
  realize its exact sign; no further low slot can be assigned to a
  new edge in completion. This strengthened chart injection is
  applied to all exceptions and pinned ordinary vertices. A
  tentative link edge cannot already force excess selected
  codegree or a K4 from known common neighbors, including the
  vertex whose link is being built.
* **fast4:** In addition, before generating low packets, all four
  exceptional high-slot induced patterns must inject into the
  projected protected high-slot charts, preserving known edges
  and nonedges. Only the protected chart's high slots are used.
* **fast5:** In addition, force every degree-nine exception adjacent
  to both degree-ten exceptions and high to at least one of them
  to be an exterior low receiver of one endpoint. The atlas
  projection checks the reasons: four high slots containing a P3
  induce P4, and five induce C5; an extra high slot in either form
  meets a P3 endpoint. The ordinary endpoint's adjacency to an
  outside vertex seen by both its high parents makes it a
  common low receiver. See ATLAS-PROJECTIONS.log.
* **fast6:** In addition, exact seed isomorphism may relabel the two
  exceptions within each equal-degree pair. The isomorphism test still
  preserves all five signed adjacency matrices, so the signed graph
  and all degree/chart constraints are preserved. The older log label
  "fixed-exception" is retained for trace compatibility.

JOBS.tsv assigns each exact signed configuration, or whole family, to
one of these implementations. The scripts verify identical labeled
seed sets in both packet orderings. Typed completions have zero
cap and whole terminals, and the Fano positive control passes both
ways. Literal coverage totals and the actual replay command are
in SUMMARY.log and replay.sh. This is not Lean-verified.
