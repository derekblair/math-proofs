# Hamilton-connectedness and Hamilton-laceability at jump five

Let \(GP(n,5)\) have outer vertices \(u_i\), inner vertices \(v_i\), and edges \(u_i u_{i+1}, v_i v_{i+5},u_i v_i\) with indices modulo \(n\). The computer-assisted proof here shows:

* **For every odd \(n\ge13\), \(GP(n,5)\) is Hamilton-connected.**
* **For every even \(n\ge12\), \(GP(n,5)\) is Hamilton-laceable**, with colors given by \(i\) on \(u_i\) and \(i+1\) on \(v_i\), modulo two.
* The remaining defined order \(n=11\) is not Hamilton-connected: it is isomorphic to \(GP(11,2)\), an old non-Hamiltonian exception. Indeed \(5^{-1}\equiv-2\pmod{11}\), and interchanging the rim and hub under index multiplication gives the usual isomorphism. This exception is not a new counterexample; a separate literal enumeration checks it.

This proves the \(k=5\) case of [Pensaert's conjecture](https://uwspace.uwaterloo.ca/items/9349e19e-79a4-4dd1-8249-3ccc53beb909/full), whose original range is \(n>3k\) and \(k>2\), and proves the corrected range for [the jump-five question in Conjecture 7.1(ii)](https://www.aimspress.com/aimspress-data/math/2021/4/PDF/math-06-04-235.pdf), where the stated \(n=11\) endpoint needs exclusion. It does not resolve arbitrary \(k\). [Hung et al., Corollary 2.3](https://ir.lib.nycu.edu.tw/server/api/core/bitstreams/1e637464-51b9-407a-b8ab-f504fe12a76b/content) already covers jump four. [Richter](https://doi.org/10.1016/j.disc.2013.02.021) proves that there is a finite determination problem for each fixed jump. [Dupuis and Wagon](https://www.dlib.si/stream/URN%3ANBN%3ASI%3ADoc-V2Z5F9ZG/eab909ad-341f-45c7-bb1b-9926f39bbfd3/PDF) report finite endpoint experiments reaching order 100 for various jumps. No priority claim is made.

## Local expansion theorem: five columns can be replaced by 35

Take five consecutive columns of a Hamilton path with both global endpoints outside those columns. Cut each chosen boundary edge into an interior and an exterior half-edge, retaining a common name at its two ends. On each side of the strip there are six possible crossing edges: one outer step-one edge (slot 0) and five inner step-five edges (slots 1–5). Index each set of inner slots in the cyclic column order of its targets. The left and right labels are distinct. There is no edge joining the two exterior sides across the interior of the strip, since an edge spans at most five column steps and the strip has at least five columns.

The interior has every actual vertex of degree two **when its boundary half-edges are included**. Because the global Hamilton path has no cycle, its interior components are disjoint paths, each with two used boundary labels. Their matching is \(M\). The corresponding exterior fragments give a perfect matching \(E\) on the same labels plus the two prescribed Hamilton endpoints. The union of these two matchings is a single path on those labels, from one endpoint to the other. Parallel matching edges count as a disconnected two-edge cycle if they occur. Conversely, whenever the matchings join into a single path, the original fragments concatenate, with their orientations chosen along that path, into one Hamilton path. This statement does not require the internal order of any fragment to stay fixed.

There are 64 possible masks of actually selected **left** edges. For each mask, the complete short-strip enumeration records all realizable \(M\). There are 217 distinct signatures total (including the mask), with an explicit literal cover for every one. At length 35:

* 206 signatures are realizable unchanged, and those expansions work for every exterior.
* For the 11 signatures not realizable unchanged, explicitly enumerate every perfect matching \(E\) of their active boundary labels and two endpoints. Of these, 3,552 join the old \(M\) into a single spanning path. In every case a realizable new \(M'\) with **identically active left and right labels** also joins that exterior into a single spanning path. A small collection of replacement covers per left mask suffices: 237 actual 35-column covers handle the full certificate.

The second step is necessary. Demanding exact preservation of all interior pairings fails, even though the intended global connectivity is always preservable. Counting only exterior degree or only one internal matching would not justify the induction.

### Independent finite enumeration and verification

The exact frontier transfer represents each current path component by a pair of live crossing stubs or fixed already processed terminal labels. At an unmarked column let \(a,c\) indicate the incoming outer edge and oldest incoming inner edge, and let \(s\in\{0,1\}\) be the spoke decision. The degree equations force outgoing bits \(b=2-a-s,d=2-c-s\), which must both be in \(\{0,1\}\). Each current vertex joins its two incidences; connecting the two ends of the same partial component would create a cycle and is rejected. The five inner slots shift by one and the new outgoing inner bit is appended. The exact state stores only the matching of labeled loose ends, so the transitions preserve precisely the relevant connectivity. Predecessors are retained to recover actual edge choices in all accepted replacements.

For the short strip an independent implementation enumerates all three-edge decisions at each of the five columns, rejects incorrect degrees and traverses the **actual strip graph**, with its 12 possible boundary nodes. It agrees exactly with the frontier signature catalogue. The 237 extracted replacement covers are similarly traversed on their own literal 35-column graphs. A separate breadth-first graph connectivity check verifies the matchings after gluing; it does not rely on the frontier state transitions. The Lean finite checker instead enumerates all 32 spoke words per left mask, uses the two degree equations (which uniquely fix the other bits), walks the actual strips, and enumerates eligible exterior matchings when an exact replacement is unavailable.

## Induction on n, preserving the requested endpoints

The base window is \(12\le n\le70\). Rotation sends the first endpoint to column zero, and reflection permits the second column to have spread at most \(\lfloor n/2\rfloor\). For an outer-inner pair orient the path with the outer endpoint first; same-layer pairs start in that layer. In even orders the color condition is \(s+\ell_1+\ell_2\) odd for spread \(s\) and layers \(\ell_1,\ell_2\in\{0,1\}\). In odd orders only distinctness is required. This gives exactly 2,729 endpoint orbits in the base window. A cyclic frontier search produces a concrete edge word for each. An independent literal traversal checks the actual graph, every degree, both endpoints, and visits all \(2n\) vertices before counting any witness. The Lean base checker traverses the explicit edge words, checks both endpoints without repeats, and checks the exact list of required orbit keys for each \(n\).

Now let \(n\ge71\), fix any admissible endpoints, and take 35 consecutive unmarked columns. Such a run exists: at most two marked columns split the other \(n-2\) columns into at most two cyclic gaps, so the longer gap has at least \(\lceil(n-2)/2\rceil\ge35\) columns. Rotate to start this interval at zero. Shorten it from 35 to five columns to form \(GP(n-30,5)\), preserving every exterior vertex and the named crossing incidence slots. All exterior edges agree after shifting their column indices by 30: direct differences are unchanged, and a wraparound edge entirely across the strip would need more than five steps even in the smaller graph. The length drop is even, so requested endpoints still meet the same parity condition if the graph is bipartite. Also \(n-30\ge41\).

By induction, use a Hamilton path joining the prescribed endpoints in the smaller graph. Its five-column interior and exterior have some pairings \(M,E\) from the exact classes above. Replace the interior by a certified 35-column cover with matching \(M'\) compatible with this particular \(E\). Rejoining the actual fragments gives one spanning path with the very same endpoints in \(GP(n,5)\). This proves the claimed infinite ranges.

## Lean verification and reproduction

Lean 4.34.1 verified the unconditional theorem [`PetersenFiveBase.generalized_petersen_jump_five`](AllOrders.lean) in one kernel process, including the generated finite certificates and the graph splice. Its conclusion is a Mathlib Hamiltonian walk between any two specified distinct vertices at orders n ≥ 12, with the bipartition condition only when n is even. The axiom audit reported only `propext`, `Classical.choice`, and `Quot.sound`. The non-Hamiltonian order 11 is a separate known exception, checked here by literal search.

Run from the repository root with Node.js and the matching Mathlib available:

```sh
lake env bash research/reports/petersen-jump-five/verify-all-orders.sh
```

The script builds the data declarations with JavaScript, then supplies them and the entire graph proof to Lean. The base catalogue and finite pump are checked using `decide +kernel`, not `native_decide` or external axioms. `JoinedGraph.lean` proves the lift for exact accepted input; `AllOrders.lean` closes that premise, applies the verified base window, and discharges the all-orders statement. `verification.txt` records the final terminal output.

`node replay.js` in this directory independently reconstructs the literal finite witnesses and runs the known order-11 check. The arbitrary-jump conjecture is not proved here. No publication priority is claimed.
