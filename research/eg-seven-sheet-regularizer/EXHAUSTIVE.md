# No deck-invariant cubic completion of the specified 238-vertex lift avoids 4, 8, 16, and 32

**Theorem.** Take edge lengths (1,1,2,2,1,29) on the tetrahedron in edge order 01,02,03,12,13,23, and its cyclic seven-sheet cover with star gains zero and chord gains (1,1,3). Subdivide to realize the lengths. If a matching of the degree-two vertices is added, is invariant under the original cyclic deck group, and produces a simple cubic graph, then that graph has a 4-, 8-, 16- or 32-cycle.

This is an exhaustive obstruction to this particular regularization route, not a proof that there is no completion without cyclic symmetry, and not a proof of Erdős–Gyárfás. It strengthens the [fixed-pairing obstruction](PROOF.md) by allowing every pairing, not just every shift of one pairing.

## Why the search exhausts the invariant completions

There are 30 quotient subdivision positions, each with seven lifts. Each degree-two vertex needs exactly one new incident edge; the new edges form a matching. If this matching is deck-invariant, the matching involution commutes with the deck permutation and therefore sends any orbit of vertices to a whole orbit. It cannot match a seven-element orbit to itself, since seven is odd and the involution has no fixed vertex. Between two different orbits, the image of sheet zero determines all the other images. Thus every candidate completion amounts to choosing a perfect matching on 30 positions and one of seven shifts for every matched pair. A proposed shifted matching orbit is illegal if it duplicates a base-lift edge. The remaining 3,018 orbit choices are precisely the candidate universe used below.

## Verified cycle exclusions

An exclusion consists of one or more matching orbits plus a particular simple target cycle already present when only those orbits are added. Every completion including that support contains the cycle. The proof never uses a failed heuristic to outlaw an assignment.

1. The unary generator gives 1,840 exclusions, each with a literal lifted witness. An independent checker reconstructs those single-orbit graphs and checks the witness. This leaves 1,178 possible orbit choices.
2. For disjoint pairs of the remaining choices, the binary generator suppresses all other subdivision positions in the immutable graph. The resulting compact edges are paths of known lengths and shift sums. A simple compact cycle found by the search expands to a simple cycle in the actual lift: different compact paths have disjoint interiors, and any parallel compact edges are still distinct. It reports 445,954 exclusions among 594,962 mutually compatible pairs. This generation is independently checked by binary_verify.cc on the actual 238-vertex graphs, without suppression, with direct length-constrained simple path search through both added orbit labels. We require that each reported exclusion has its claimed target-length cycle; completeness of this generator is not needed for the negative proof.
3. The remaining certificate global_witnesses.jsonl consists of 66 larger supports, each with an explicit simple lifted cycle. The independent Python checker builds the immutable graph and just the named support for each witness. It checks its vertex count, distinctness, edges and support, before using the exclusion. A lazy discovery run had generated 2,247 such clauses; 66 suffice.

## Exact final search

The independent verifier reconstructs the candidate universe, deletes validated unary exclusions, and selects one orbit incident to an as-yet uncovered subdivision position. It tries every such candidate not already eliminated. A choice eliminates all other choices touching its two positions, as well as every binary incompatible choice. A higher-arity obstruction eliminates a branch once its whole support is selected, and eliminates its last missing choice when all others have been selected. These eliminations preserve every potentially valid matching. Recursion either produces a complete assignment or proves that each branch has an uncovered position with no remaining choice. It exhausts the tree after **2,192 search nodes** with no matching. The independent verification is a proof of this finite instance; neither a floating-point solver nor an uncertified timeout participates.

The original discovery used the bitset search in exact_search.cc and an exact meet-in-the-middle cycle oracle. The published replay below instead checks the binary exclusions independently and uses verify_global.py for final search.

~~~sh
g++ -O3 -std=c++17 unary.cc -o unary
g++ -O3 -std=c++17 binary.cc -o binary
g++ -O3 -std=c++17 binary_verify.cc -o binary_verify
./unary 32 > unary_witnesses.jsonl
python orbit_pool.py unary_witnesses.jsonl > pool.txt
./binary 32 < pool.txt > binary_witnesses.txt
./binary_verify < binary_witnesses.txt
python verify_global.py unary_witnesses.jsonl binary_witnesses.txt global_witnesses.jsonl
~~~

No Lean verification is claimed. The result concerns edge addition on this one weighted lift under its specified deck action, not edge rewiring or adding more vertices.

## Both minimum-size cyclic examples are now excluded

The [minimum-weight classification](../erdos-gyarfas-weighted-k4-five-dyadic/FIRST-FAILING-DEGREE.md) can be sharpened: at total weight 36, all 24 negative tuples of labeled weights and normalized cyclic gains collapse to two classes under relabeling the tetrahedron and rescaling the deck coordinates. Both have weights (1,1,2,2,1,29), with chord gains respectively (1,1,3) and (1,1,5). The script min_seven_orbits.py in that directory checks every tuple and canonicalizes by shifting the star gains back to zero after each base relabeling. Such transformations preserve the deck-invariant matching question.

For the second class the same replay excludes 1,842 unary orbits, leaving 1,176. It reports 448,027 binary exclusions among 592,365 pairs, all separately verified in the actual 238-vertex lifted graphs. Unary and binary exclusions alone give a contradiction: the independent Python search exhausts **301** nodes without any larger clauses. Thus **neither minimum-size cyclic example has a deck-invariant cubic completion avoiding the first four dyadic lengths**.

~~~sh
g++ -DEG_LAST_GAIN=5 -O3 -std=c++17 unary.cc -o unary-g5
g++ -DEG_LAST_GAIN=5 -O3 -std=c++17 binary.cc -o binary-g5
g++ -DEG_LAST_GAIN=5 -O3 -std=c++17 binary_verify.cc -o binary_verify-g5
./unary-g5 32 > unary-g5.jsonl
EG_LAST_GAIN=5 python orbit_pool.py unary-g5.jsonl > pool-g5.txt
./binary-g5 32 < pool-g5.txt > binary-g5.txt
./binary_verify-g5 < binary-g5.txt
EG_LAST_GAIN=5 python verify_global.py unary-g5.jsonl binary-g5.txt /dev/null
~~~
