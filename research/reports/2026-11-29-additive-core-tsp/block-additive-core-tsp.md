# Polynomial-space directed TSP with a supplied block-additive core

**Theorem.** Given a complete directed graph on n labeled vertices with arbitrary signed binary-integer arc weights, suppose the input includes a strict-majority core U of size p=n−m and a decomposition of the weights there:
```
w(u,v) = f(u)+g(v)+K[rowType(u),colType(v)]   (u,v in U and u != v).
```
The row-type map uses a types, the column-type map uses b types, independently; all arcs touching the m other vertices are unrestricted. For each fixed a,b, the exact minimum Hamiltonian tour cost can be found in polynomial space and, for every real t≥1, in time bounded by
```
(2t+sqrt(ab))^(2m) (1+4/t²)^p · 2^O(log²(n+1)) · (n+1)^O(ab) · poly(weight bit length).
```
A streaming realization, with space polynomial in the total input size with a degree independent of a,b, has the same bound with the subexponential and type-dependent factors replaced by 2^O(ab·log²(n+1)).

In particular, assuming the displayed type limits:
- With at most two row and two column types and p≥.75n, the time is O*(3.73^n).
- With at most two row and two column types and p≥.90n, the time is O*(1.875^n).
- With at most eight row and eight column types and p≥.90n, the time is O*(1.995^n).

Here O* suppresses polynomial factors. The theorem does not require a low-rank condition on the arbitrary crossing weights. It gives no algorithm at those bases for arbitrary TSP, and no priority is claimed.

## 1. Separate the labels and their ports

Subtract all f and g potentials from their respective rows/columns, including the crossing arcs, and add back their total at the end. The normalized internal score is K. For n≤1 use the empty tour convention. If m=0, all labels are handled as typed individual bridges in §4. Otherwise d≥1: more core than outside vertices guarantees at least one nonsingleton maximal core run in every tour.

As in the [one-type analysis](additive-core-tsp.md), guess the s named singleton core labels C, and the two d-element sets A and B of outside sources and sinks of the residual paths. We have d+s≤m and 2d+s≤p. Removing the d multivertex core runs leaves a cover by outside-to-outside paths on X=(V\U)∪C. Forbid arcs between two distinct C labels, since they would not be singleton runs. A vertex in both A and B is an isolated path.

Each actual multivertex run has a first core label just after a sink in B (an **entrance**) and a last core label just before a source in A (an **exit**). Guess the row type of each entrance and the column type of each exit, at most (ab)^d choices. Only these ports will touch a scored internal core edge; no guess of the other type of each endpoint role is needed.

## 2. Assign labels to crossing roles

Guess a table H whose H[i,j] is the number of remaining core labels having row type i and column type j that will be used only in the middle of a run. Its total is p−s−2d; its entries are bounded by the inventory of U\C. A square assignment has one row per entrance and exit role and H[i,j] zero-cost dummy rows for each joint type. The columns are the distinct labels in U\C. The entrance/exit rows allow exactly their requested row/column type, at the weight of their directed crossing arc. The dummy rows allow exactly their joint type. A minimum-cost integral assignment thus handles both crossing weights and the middle inventory. Equivalently, use min-cost flow with an exact capacity per consumed joint type. Signed weights do not change either formulation.

If implementing an unrestricted integer Hungarian algorithm, put a penalty M=(2N+1)(B+1) on each forbidden entry, where N is the assignment dimension and all allowed entries lie in [−B,B]. Every matching using a penalty costs >NB, and every valid matching has cost ≤NB. Reject an answer larger than NB. The number of extra inventory guesses is (n+1)^O(ab), not an extra factor exponential in d.

## 3. Record how outside paths connect types

The residual path from a source with preceding core exit column type j to a sink with following core entrance row type i contributes one unit to D[j,i]. Knowing D, but not the identities of the paired endpoints, is enough for the core stitching.

Order the sources, remove isolated endpoint overlaps, and concatenate the residual paths omitting their sources. The remaining q=m+s−d labels form a permutation ending in a sink. If a sink v is the kth encountered, it ends the path of the kth remaining source and therefore contributes its single known cell to D. Isolated paths add a fixed offset. For a fixed subset subproblem, the number of preceding sinks and the number of sinks in its left half determine the incoming rank for the right half. Record and charge each sink contribution at the leaf for that sink. This allocates the profile additively across any split. The transition cost from a sink to the next nonsource is charged as the arc from the next source, not from that sink. An initial source arc is charged separately.

A subproblem contains the label subset, the preceding sink count, and its two boundary labels, and returns a map from transition tables to minimum internal transition costs. Split the subset into equal halves, enumerate the split and boundary labels at the seam, recursively compute the two maps and min-plus convolve them with the fixed seam cost. Nonnegative tables have at most (n+1)^(ab) possibilities; one map per live recursion frame (plus a constant number of child maps) is polynomial space for fixed a,b. The nonmemoized recursion tree has 4^q·2^O(log²(n+1)) nodes: along a branch the sum of the subproblem sizes is at most 2q+O(log n), and subset/endpoint enumeration adds only polynomial factors per level. Full-map convolution costs only one extra (n+1)^O(ab) factor per node, not per level in the exponent. Minimize over initial and final labels and add the fixed isolated paths.

The uniform-space variant instead handles one required transition table at a time and enumerates ways to split each required table at the seam; this adds (n+1)^O(ab) branching per level, and stores only polynomial-size counters and a polynomial number of frames.

## 4. Stitch by an Euler circuit on two layers

Use abstract ports X_i (outgoing row ports) and E_j (incoming column ports). There are exactly two classes of directed edges:

1. **Bridges E_j→X_i.** Individually distinguish every middle core label of joint type (i,j), with multiplicity H[i,j]. Also individually distinguish every outside path counted by D[j,i]. The latter token represents the path together with the already assigned exit label at its start and the already assigned entrance label at its end, and the already charged crossing arcs.
2. **Scored edges X_i→E_j.** Each is one internal core arc of weight K[i,j]. Enumerate its nonnegative multiplicity for each cell; the two margins must balance the reverse bridges. Require all ports of positive degree to be weakly connected. For fixed a,b there are at most (n+1)^(ab) multiplicity tables. One can alternatively guess an undirected spanning tree on active ports, require every tree edge not yet present as a bridge to have score-edge multiplicity at least one, and solve the remaining fixed-margin integral transportation problem.

A balanced, weakly connected directed multigraph on its active ports has an Euler circuit. Its edges necessarily alternate scored and bridge edges. Expand each bridge into its actual labels and interpose the actual internal scored arc to the next bridge. Bridge tokens partition all actual labels: a middle token contains one, and an outside token contains a residual path and two distinct crossing labels. Thus the expansion is one Hamiltonian tour, with no subtours and no use of a self-loop on actual labels. Consecutive bridges are distinct when at least two exist, including across the cyclic seam. When there is only one bridge and n>1, it is the outside path token with distinct assigned entrance and exit, so its closing internal arc likewise joins distinct labels. Every pair of consecutive outside path tokens is separated by at least one scored arc, and every declared nonsingleton core run contains its two distinct assigned boundary labels. The reverse decomposition of every literal tour meets all these constraints.

The optimal crossing assignment, optimal path cover for D and optimal connected scored transport can be minimized independently after H,D and the boundary types are fixed. Their physical labels are disjoint where necessary, and the directed Euler expansion works for each minimizer. This establishes exactness, not just a cycle-cover lower bound.

## 5. Time bound and provenance

Omitting common subexponential/polynomial factors, the search costs at most
```
Σ_{d+s≤m} C(m,d)^2 C(p,s) (ab)^d · 4^(m+s−d).
```
Multiply by t^(2(m−d−s))≥1. With z=√(ab), the d-sum is dominated by the square of the sum of C(m,d)(z/(2t))^d; by the binomial theorem the resulting bound is (2t+z)^(2m)(1+4/t²)^p. For t≥1 and a,b≥1, the per-outside factor is larger than the per-core factor. One compares only the weakest allowed core ratio. At p/n≥.75 and z≤2 use t=7/2 and exact certificate 81(65/49)^3<(3.72)^4; at .90 and z≤2 use t=6 and 196(10/9)^9<(1.87)^10; at .90 and z≤8 use t=29/4 and (2025/4)(905/841)^9<(1.992)^10. The stated bases allow slack for the 2^O(log² n) factor. Further exact rational certificates give a strict base below four for the following (upper bound on both type counts, t, minimum core fraction): (2, 16/5, .731), (3, 7/2, .745), (4, 19/5, .755), (8, 19/4, .781), and (16, 6, .805). These use a common pre-overhead base <3.999.

When a=1 or b=1, absorb the remaining type term into a column or row potential and use the stronger one-type bound. More generally identical type rows/columns modulo an additive potential may be merged first. If there are no outside vertices, this is a special case of known Many Visits TSP, not a new tractability claim. See [Cosmadakis and Papadimitriou (1984)](https://doi.org/10.1137/0213007) and [Kowalik et al. (ESA 2020)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2020.66) for exact many-visits algorithms and connected-support transport. The present additional step is coupling typed compression to **arbitrary label-dependent crossing arcs and arbitrary outside weights** via the path-cover profiles and joint assignments. See [Andoni et al. (2026)](https://arxiv.org/html/2607.11311v1) for the general space-time tradeoff. The known results cited here do not establish this same bound for the outside-plus-core model.

Run `python3 block-additive-core-tsp.py --self-test` for the exact-cost prototype. Its replay covers 136 literal tours with signed binary-integer weights, 108 cover profiles, 192 quota-constrained integer assignments, and 112 connected transports, including deliberate disconnection traps. A structurally independent tiny replay, `python3 block-additive-independent-replay.py`, checks another 1,029 tours and the five sub-four certificates. The independent test uses caching and literal label assignments on purpose; the main solver is the nonmemoized fixed-type construction. Neither is a large-instance performance benchmark; the prototype returns the optimum cost, not a reconstructed tour.

The Lean companion checks the tilt factor identity, the two-layer degree condition, and exact numerical comparisons. The complexity and tour argument are written mathematics, not end-to-end formalized.
