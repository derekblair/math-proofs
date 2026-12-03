# Seven is the first cover degree that can lose all dyadic cycles

**Theorem.** Give the six edges of \(K_4\) positive integer lengths. Suppose at least five of its seven simple circuits have lengths that are powers of two. Then **every cover with at most six sheets**, with arbitrary edge permutations, has a simple power-of-two cycle. Conversely, **each of the three five-circuit subset orbits** admits a connected cyclic seven-sheet cover without a power-of-two cycle. Also, no positive real edge weighting of \(K_4\) can make six of its simple circuits have dyadic lengths, so increasing five to six cannot repair the seven-sheet failure.

In degree five the sharper four-circuit classification is exactly the same as in degree three: among five four-circuit subset orbits precisely three force a dyadic cycle. This note does not classify four prespecified circuits in degree six. The weight expansions of the counterexamples have degree-two subdivision vertices; none refutes Erdős–Gyárfás.

## Monodromy reductions

A simple base circuit of dyadic weight lifts to a simple circuit of dyadic weight times an orbit size of its edge-permutation product. Hence an orbit of size a power of two suffices. On one, two, or four sheets every permutation has such an orbit: without it, every orbit would have length at least three, and the only way to partition four using parts at least three is a single part of size four. The three-sheet case is [the preceding theorem](PROOF.md).

Normalize the star tree to the identity by vertexwise sheet relabeling, leaving the three normalized chords. In order \(012,013,023,123,0123,0132,0213\), the base circuits have sign forms equal to the seven nonzero linear forms on the three chord signs over \(\mathbb F_2\). In degree five the only bad orbit partition is a single five-cycle (the partition \(3+2\) has a good orbit of length two). Its sign is even. If none of four or more designated dyadic circuits already lifts, their forms span, and all three chords are even. Each orbit representative of a five-subset or the tested four-subsets contains \(012\), so we can conjugate chord \(12\) to the standard five-cycle. Enumerate the remaining two permutations in \(A_5\) up to its five-element rotation centralizer. This covers all residual labelings, and the verifier requires that every designated monodromy remain a five-cycle.

In degree six the only bad orbit patterns are a six-cycle and two three-cycles. These have different signs, so the parity shortcut no longer applies. Every five-subset orbit representative contains \(012\) and \(013\). Normalize chord \(12\) to one of the two bad representatives; chord \(13\) must also have a bad pattern. Enumerate the second chord under the centralizer of the first and then the third under their joint stabilizer. Require the third to have a bad pattern when \(023\) is among the designated circuits; otherwise allow all of \(S_6\). Reject labels where any other designated circuit has a good orbit. This is exhaustive by successive orbit representatives, not random testing.

## Exact unbounded length reduction

The method in [PROOF.md](PROOF.md) applies unchanged. Given the incidence matrix \(A\) of the designated circuits, Fourier–Motzkin projects positivity of the six edge weights to strict homogeneous inequalities in the designated lengths \(b\). Integer coefficient norms are less than eight in the positive cases. Exponent gaps are capped at a value \(h\) with each coefficient norm strictly below \(2^h\). A separated higher block has a nonzero integer contribution in units of its smallest power of two, larger than the sum of all lower blocks. Zero contributions remain zero, so this preserves every sign.

Enumerate actual simple circuits in the normalized 20- or 24-vertex lift, recording their edge-use vectors \(v\). Retain identities \(v=yA\) with \(y\) nonnegative and a power-of-two common denominator. For each clipped feasible profile, an identity using just one exponent block and giving a dyadic length survives every uncapping and the common rescaling. A denominator that is a power of two cannot affect this conclusion. The actual original positive integral lengths ensure the lifted simple circuit has an integral length at least three, hence at least four when dyadic.

The five-sheet proof checks 4,856 feasible profile/label pairs across the three five-subset orbits (20, 20, and 28 residual labelings), and 10,176 such pairs for the three forcing four-subset orbits. The six-sheet proof checks 82,655 pairs across its three orbits (257, 257, and 352 residual labelings). In the at-most-five assertion, six prescribed circuits have two orbits according as the omitted circuit is a triangle or a square. Their square incidence matrices are invertible; twice their inverses are integral and have row norms at most four. No clipped profile satisfies positivity in either case. There are 367,927 normalized ordered labelings tested per orbit before removal of repeated profiles across gap choices.

## Exact negative examples

Use edge order \(01,02,03,12,13,23\). Voltages on the star are zero, and the three displayed voltages label \(12,13,23\) in this order.
    
| Sheets | Edge lengths | Voltages | Seven base lengths in order |
|---|---|---|---|
| 5 | (1,1,6,6,1,57) | (1,1,1) | (8,8,64,64,70,60,14) |
| 5 | (5,1,1,2,2,56) | (1,1,0) | (8,8,58,60,64,64,6) |
| 7 | (1,2,1,1,2,29) | (1,1,2) | (4,4,32,32,32,34,6) |
| 7 | (1,2,16,1,239,14) | (1,3,2) | (4,256,32,254,32,256,258) |
| 7 | (4,3,31,1,29,476) | (1,3,0) | (8,64,510,506,512,512,64) |

All covers here are connected: the first chord generates the cyclic sheet group, while the star joins the four base fibers. The negative replay exhausts the direct weighted cycle spectra of sizes 31, 9, 71, 195, and 232; not one weight is dyadic. This weighted DFS does not depend on the uniform-identity strategy used in the positive proofs.

Run the exact replays with SymPy:

~~~sh
python verify_five_seven.py
python verify_six_sheets.py
~~~

There is no end-to-end Lean check. The theorem concerns this fixed weighted core. It should not be conflated with the [singly subdivided tetrahedron result](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/proof/) or with the minimum-degree-three conjecture.

## Minimum total weight for cyclic seven-sheet examples

The minimum base total edge weight is **36** for the cyclic seven-sheet obstruction with five dyadic circuits. For example, at that weight the lexicographically first tuple found by the replay is (1,1,2,2,1,29), with chord voltages (1,1,3). The earlier weight-36 example also attains the bound. The replay scans positive ordered six-tuples by increasing total, checks their seven exact circuit lengths, and tests all normalized nonzero gains that avoid a trivial dyadic lift. Every nonzero gain tuple can be scaled to make its first nonzero entry one, since seven is prime; zero is trivially safe. The first failure came after 1,623,687 weight tuples (655 with five dyadic circuits) and 16,502 normalized nontrivial cover tests. The corresponding expanded cyclic counterexample has 238 vertices, since each sheet contributes total weight minus two. This is a minimum for this cyclic weighted model, not for arbitrary seven-sheet permutations and not for cubic graphs.

~~~sh
python smallest_seven.py
~~~

At this minimum, there are exactly two weighted cyclic presentations up to base permutation, tree-gauge normalization and a common unit rescaling of the \( \mathbb Z/7\) gains: both use (1,1,2,2,1,29), with gains (1,1,3) or (1,1,5). There are 24 negative tuples with normalized gains before passing to these equivalence classes. The separate [regularization proof](../eg-seven-sheet-regularizer/EXHAUSTIVE.md) exhausts the deck-invariant cubic matchings on both, not the arbitrary matchings.

~~~sh
python min_seven_orbits.py
~~~
