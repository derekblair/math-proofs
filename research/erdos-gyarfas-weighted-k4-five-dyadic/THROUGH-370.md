# Exhaustive starting-lift catalogues through 370 vertices

The expanded seven-sheet lift of a positive-integer-weighted tetrahedron has \(7(\sum_e w_e-2)\) vertices. The range through 370 vertices is therefore exactly the positive weights with total at most 54. This range is relevant to seeking improvements to finite cubic avoidance bounds, but the weighted lifts themselves have degree-two vertices and are not cubic.

**Theorem.** Among cyclic seven-sheet covers of such tetrahedra with five dyadic base circuits and at most 370 expanded vertices, the completely dyadic-free covers are exactly the two classes at 238 vertices previously described in [FIRST-FAILING-DEGREE.md](FIRST-FAILING-DEGREE.md). The equivalence here is base relabeling and cyclic voltage gauge/scaling, not an assertion about equivalence of arbitrary weighted graph presentations. Both classes admit no deck-invariant matching completion avoiding 4, 8, 16 and 32 by [the exhaustive matching proof](../eg-seven-sheet-regularizer/EXHAUSTIVE.md).

For an important distinction, requiring the starting graph to avoid only 4, 8, 16 and 32 is much weaker. In the same bounded intake, **26,532** normalized labelled weighted voltage pairs pass that weaker test, in **1,158** classes under the same presentation equivalence. Thus the theorem does not close all searches for a cubic avoidance bound through 370: those other starting lifts have a longer dyadic cycle and can still be candidates for a completion avoiding the first four.

## Two independent exhaustive enumerations

* The C++ program loops through all 25,827,165 ordered positive six-tuples with sum at most 54. Exactly 2,220 have at least five dyadic base circuits. Normalize the first nonzero chord gain to 1, which is exhaustive in the cyclic prime field by scaling, and reject a labeling immediately if a designated dyadic base circuit lifts unchanged. For the other labelings the program enumerates simple cycles on the literal 28-vertex weighted lift, caches their edge-incidence vectors, and tests exact weights. This records 24 fully dyadic-free labelled pairs, all at total weight 36 and forming the two minimum classes, or 26,532 when the dyadic check is capped at 32.
* The Python program independently reconstructs the 2,220 eligible weights by enumerating **five prescribed dyadic equations**, rather than looping through all possible weights. For each of the 21 five-subsets, use the five possible independent rows and one free coordinate to solve the six edge weights. Every designated length lies in {4,8,16,32}, since it is between 3 and 54. Try the at most 54 possible free coordinate values, restricting first to positive weights and the total cap. Deduplicate and replay each normalized cover with its independently coded simple cycle enumerator. It asserts exact equality of both output sets with the C++ enumeration.

~~~sh
g++ -O3 -std=c++17 seven_limit.cc -o seven_limit
./seven_limit 6 54 > all-powers.txt
./seven_limit 6 54 32 > through32.txt
python bounded_partition_replay.py 54 16777216 all-powers.txt
python bounded_partition_replay.py 54 32 through32.txt
python bounded_canonical.py through32.txt through32-classes.jsonl
~~~

No Lean verification, classification of arbitrary seven-sheet permutations, or claim about the full Erdős–Gyárfás conjecture.
