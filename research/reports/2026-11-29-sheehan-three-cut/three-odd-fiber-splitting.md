# Degree-four splitting of two defect fibers, and a complete parity census through order fifteen

This work studies a sufficient parity test for Sheehan's conjecture. Its universal form remains open. The exact order bound below verifies that stronger parity test, not merely existence of another Hamiltonian cycle at these orders.

## 1. A split that can use both switched edges

Let R be red Hamiltonian with three odd complementary green cycles. Choose a red crossing edge uv between different green cycles, and expose u and v in their respective near-perfect green matchings. In the third odd green cycle take three successive vertices z,y,z'. Exposing z or z' switches one green matching edge, using respectively yz' or zy. Let H_z and H_z' be the two red-plus-matching graphs.

In their union suppress the fixed red segment through the degree-two vertices u,v to a single individually labeled edge f (possibly parallel to an existing green edge, which remains distinct). This gives a multigraph K cubic everywhere except at y. The four incident edges of y are two red r1,r2 and two green g1,g2. Count Hamilton cycles of K through f by the two incident edges used at y, writing h(e,e') for that count.

Also count **figure-eights** in K through f: spanning unions of two edge-disjoint cycles meeting only at y, classified by the pairing of the four edges at y. Each loop uses a different pair, and f lies on exactly one of the loops. The three pairings are
    A = (r1 r2 | g1 g2),    B = (r1 g1 | r2 g2),    C = (r1 g2 | r2 g1).
Let the corresponding counts be F_A,F_B,F_C.

For any pairing P, split y into two degree-three vertices joined by a new edge, distributing the two sides of P to the new endpoints. In this cubic multigraph the number of Hamilton cycles through the labeled f is even by [Thomason's edge theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf). Those using the new splitting edge correspond to the cycles h(e,e') selecting one edge from each side of P. Those avoiding the new edge correspond to figure-eights in K of the **other two** pairings, since the two portions of a single split Hamilton cycle travel between the two new vertices. Hence
    sum of h across the split P ≡ sum of F_Q with Q≠P (mod 2).
The identity allows f itself to be incident at y; it is retained as a distinguished edge through the splitting. Labels also handle a parallel f.

For P=A the left side equals h_z+h_z' modulo two: each single fiber allows its own green edge, and the red-red pair appears twice. For either P=B or P=C the left side includes the reference red-red cycle and possibly both green edges on one Hamilton cycle. Consequently if F_A+F_B or F_A+F_C is even, there is a second Hamilton cycle in the union. This can work even if the two single-fiber counts are both odd. If the union has no alternate, then F_B=F_C and F_A has the opposite parity. This necessary pattern is not proved impossible in general.

## 2. Exact nonredundancy and an aggregate parity obstacle

Take red order 0,1,...,8 and green triangles (0,2,6), (1,8,4), (3,5,7). With fixed red uv=0–1, the exposures (3,5,7) give exact counts (1,3,1). With exposure fixed at 5, the three crossings between the first two green cycles each give count three. Summing counts over all red crossings and all permitted exposures gives 49, odd. This rules out a blanket proof by asserting an even total in any of those three sums; it does not refute the existence of an even individual fiber somewhere.

The union of the two odd fibers at 3 and 7 gives F=(0,2,0) and exactly one through-f Hamilton cycle using both green edges at y=5. This verifies all three split identities literally and supplies a second cycle through the same red uv even when the two selected single fibers are odd.

## 3. Exhaust the stronger parity statement at all orders through 15

The stronger statement tested is: there exists **some** red crossing uv (the two green cycles may be chosen freely) and **some** exposure z in the third green cycle for which h_z is even. Positivity is automatic since R is present. If R contains three consecutive vertices of different green colors, expose those three. They form a contiguous degree-two run in the red-plus-matching graph, and compressing it to a labeled edge puts every Hamilton cycle through that edge in a cubic graph. The classical parity makes its count even. Thus only red color words without a rainbow triple require enumeration.

Take the lengths sorted. At order at most 15, the possible triples of odd lengths at least three are exactly the seven rows below. Fix red vertex order by labeling its positions. Enumerate color words with the prescribed multiplicities; reject adjacent same-color red vertices for any triangle. Quotient the remaining no-rainbow words by rotations, reflections and permutations of **equal-sized** colors. Generate every green cycle on each color class by fixing its smallest position first and quotienting reversal, and reject any cycle sharing a red edge. For every valid wiring compute h_z mod 2 using the literal Hamilton path recurrence starting with the ordered red edge uv. This proves the parity test at all seven size profiles.

| Green lengths | Canonical no-rainbow color words | Valid green wirings | All-odd wirings | Minimum number of even choices among checked wirings |
|---|---:|---:|---:|---:|
| 3,3,3 | 0 | 0 | 0 | — |
| 3,3,5 | 0 | 0 | 0 | — |
| 3,3,7 | 0 | 0 | 0 | — |
| 3,5,5 | 1 | 8 | 0 | 15 |
| 3,3,9 | 2 | 17,280 | 0 | 3 |
| 3,5,7 | 16 | 3,868 | 0 | 5 |
| 5,5,5 | 67 | 1,426 | 0 | 6 |

Reproduce by compiling parity-census-through15.cpp with C++20 and running it, and by running split-fixture-replay.py. Lean checks the finite list of possible lengths and the parity implication of the split; the census and full graph lift are not Lean-formalized. These results were inspired by interactive Gemini 4 Neon xhigh and were independently reconstructed and checked, including graph classes not addressed in its informal small-order argument. No unrestricted three-odd-cycle result or priority is claimed.
