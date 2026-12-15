# Excluding a 12/15 independent-hole split at the 1,371 endpoint

This is a source-first, exact computer-assisted exclusion of one branch in the prescribed Q9 eight-leaf-star problem, **not** a global upper bound of 1,370. If the optimum is 1,371, a maximizing signing with as few positive center edges as possible has independent holes. This appendix excludes the 12/15 split of 27 holes for that necessary normal form. It does not exclude every raw signing with 27 positive center edges, the other 13/14 split, or smaller feasible hole totals.

## Reduction

Switch the fully frustrated lower adjacency to the retained-spin gauge, and let U be the retained vertices (negative center edges), W the holes (positive center edges). At a maximum one can minimize the number of holes and use independent holes: if a hole has an incident hole edge, filling it and choosing its better spin gains at least one less than its number of hole neighbors, never decreasing the score. Then the score is 1024 + E + k, with k = |W| and E the signed retained-edge sum. Write t = A 1_U and q(x) for the number of hole neighbors, where A is the lower signed adjacency and A² = 8I. A retained field is nonnegative by spin flipping and has parity q(x); at a hole it is zero, since a nonzero even field would make filling it improve the score.

At 1,371 and k = 27, E = 320. On shore i the exact slack is

    sum over U_i of (t_x−2)(t_x−3) + sum over W_i of t_x²
    = 8(128−k_(1−i)) − 5E + 6(128−k_i) = 2k_i−24.

Thus the 12-hole shore has every retained field either 2 or 3. On the other shore, let a,b be signed counts toward those fields. Then a + b = t_x and 2a + 3b = 8 at a retained vertex, forcing |3t_x−8| + |8−2t_x| ≤ 8. Together with nonnegativity this restricts t_x to 2, 3, 4. Slack 6 implies exactly three field-4 vertices on the 15-hole shore. In particular C_i = sum over shore i of floor(q(x)/2), the collision pressure on the shore, is 16 on the 12-hole shore and 4 on the 15-hole shore; these values follow by counting the 88 odd fields on each shore and using sum q = 8k_(1−i).

## Exact case coverage

Classify the distance-two graph of the 12 same-parity holes, using their collision pressure 4 on the opposite shore. Four holes incident to the same midpoint would consume at least eight pressure (two at that midpoint plus one at each of six distinct alternate midpoints), so its maximum incident hole count is three.

If no midpoint sees three holes, each distance-two pair contributes exactly two separate pressure units: there are two pairs, either sharing an endpoint or disjoint. In the shared case the two step supports must be disjoint, else the endpoints form a third pair; normalize the three holes to {0,3,12}. In the disjoint case normalize the first pair to {0,3}. On the second pair (a,b), the remaining symmetries permute the first two axes and the remaining six axes separately, may translate by 3, and may reorder a,b. Their two multisets of bit columns are a complete orbit invariant under those operations. The short pairs.py enumerates every second pair with no cross distance-two pairs and produces 12 representatives.

If a midpoint sees three holes, move the three neighboring holes to {0,3,5}. The midpoint and the three alternate pair midpoints exhaust pressure 4. Any additional distance-two pair must use two of those four midpoints, whose only possible extra hole besides the three originals is the fourth tetrahedral vertex 6. Thus the only remaining cases are the triangle and tetrahedron {0,3,5,6}. Outside the fixed normalized set all remaining holes in every case are distance-two isolated, including from the fixed set. All coordinates above are full Q8 masks and all normalizations preserve the parity shores.

## Certificate

Even weaker spin-independent necessary constraints already give contradictions in all 15 cases. The CNF chooses Boolean holes and the three field-4 sites. Independence, parity, counts and pressures determine the classes at every vertex. For each vertex, let n_2,n_3,n_4 count its neighbors of each retained field type. Its signed counts satisfy

    a + b + c = t,      2a + 3b + 4c = 8 1_U,

by A² = 8I. A signed count belonging to n_j neighbors lies in [−n_j,n_j] and equals n_j modulo 2. The generator enumerates the entire small table of local counts rather than solving for a globally consistent signing. Every actual signing in the branch would satisfy every clause. Plain pressure and disjointness are not enough: geometric-support.txt gives a concrete counterexample to a geometry-only approach, and test_support.py demonstrates why it fails the necessary signed-field condition.

Run CADICAL=/path/to/cadical JOBS=4 bash replay.sh. This regenerates the CNFs and textual LRAT proofs with CaDiCaL 2.1.2 and checks every proof with the standalone positive-hint verifier reused from the companion dossier. The tests here do not formalize the reduction or the LRAT proofs in Lean. All 15 freshly generated certificates were independently checked on a clean replay. CERTIFICATE-SHA256SUMS records the exact generated CNF and LRAT digests from two agreeing CaDiCaL 2.1.2 runs. For another CaDiCaL build that produces a different valid trace, set CHECK_REFERENCE_HASHES=0; every proof must still pass the positive-hint checker. This is not a result about the unrestricted Erdős #86 question.
