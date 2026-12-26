# Adaptive exact period search and sparse repair of near-periods

The two results here address different limitations of full Walsh-span discovery. The first adapts to an unknown small quotient; the second gives an exact counting algorithm even with completely full Fourier span if several supplied directions disagree only rarely.

## Learn a small quotient with a witness-producing period verifier

Let S be an exactly evaluable real function on F₂ⁿ. Write P for all its exact XOR periods, and d=n−dim P. Assume a verifier that on v either certifies v∈P or outputs x with S(x)≠S(x⊕v), in T(n) time. Then in at most n verifier calls and poly(n)·2^d local arithmetic and score evaluations, deterministically find a basis of P and a coordinate subspace of coset representatives.

Process standard coordinates e one at a time. Maintain a coordinate subspace U with U∩P=0, and a list C of probes such that the tables A_c(u)=S(c⊕u) on U, jointly over c∈C, have no common nonzero period. Begin at U=0, with C containing zero. Compare A_c with B_c(u)=S(c⊕e⊕u). Any possible local translation a∈U with B_c(u)=A_c(u⊕a) for all c,u is unique: two would differ by a common period. Compute it without enumerating shifts. Walsh transforming both tables, the relations are B̂_c(f)=(−1)^(f·a) Â_c(f), which reject support or exact signed-magnitude mismatches and give a linear system in a from the relative signs. The union of nonzero Walsh supports spans the dual of U by the no-common-period invariant. This system gives the unique offset or none.

If the local candidate exists, query v=e⊕a. On acceptance, record v and keep U. On rejection, add the witness x as a probe and add e to U. If no local candidate exists, add e to U directly. Every true relation e⊕a∈P would have passed the local test, so whenever U grows it remains disjoint from P. Old nonzero periods of sampled tables remain excluded because the old restrictions are still present. A new nonzero direction in the expanded space would have form e⊕a and would need to be the unique former candidate; the probe x excludes it by using the two entries indexed by 0 and e⊕a. Thus |C|≤d+1. The recorded vectors have distinct skipped coordinates and only selected coordinates in their other positions, so are independent. Every processed coordinate lies in their span plus U; at the end this proves they span P and U is a direct complement. For freely provided exact score evaluations, local work is polynomial times 2^d; each function call incurs its own evaluation cost.

For a signed sum of linear threshold outputs the exact verifier uses subcube energy
```text
 E_v(A)=Σ_{x in coordinate subcube A} (S(x)−S(x⊕v))².
```
The difference is a signed sum of twice as many threshold gates, with flips and restrictions absorbed into affine forms. Expanding the square, each gate intersection is an exact 2D dominance count on the two half-assignment lists. This gives poly(input)·2^(k/2+O(1)) for a k-free-variable subcube. Zero energy gives certification; otherwise choose a positive-energy child to find the witness. Total verifier time poly(input)·2^(n/2). Consequently the exact discovery and quotient count take poly(input)·(2^(n/2)+2^d). Capping growth of U at floor(2n/3) and falling back when necessary gives the better of this and the earlier uniform 2^(2n/3+O(1)) guarantee, up to polynomial factors.

For the dense quadratic model of QUADRATIC-FOURIER-SYMMETRIES.md, each square term uses at most 2q tests, and the deterministic all-edge backend applies to subcube energies directly. With Λ=(q+1)²log(q+2) and Λ log n=o(n), the verifier takes poly(input)·2^(n−Ω(n/Λ)). To obtain a witness, for restrictions with at least n/2 free bits its conditions still hold; below that, direct enumeration is cheaper. Thus small quotients keep the full saving in this model, without the Λ² term needed by the dimension-independent prefix algorithm. This does not verify periods of an unrestricted wide final threshold label.

## Recover and repair sparse disagreements exactly

For a signed linear threshold score S, let v₁,…,v_d be any supplied independent XOR directions and let K_i=|{x:S(x)≠S(x⊕v_i)}|, K=Σ_i K_i. Exact threshold counting is possible without being given K_i in
```text
 poly(input) · [ 2^(n−d) + 2^(n/2) Σ_i sqrt(K_i+1) + K + 1 ].
```
This is not an algorithm for finding promising near-period directions. One may always fall back to exhaustive counting if the discovered defect budget is too large.

For each direction, enumerate all disagreements by recursively testing the exact subcube energy above. Delete zero-energy nodes and output the positive-energy singleton leaves. At depth ℓ the number of visited prefixes is at most min(2^ℓ, 2K_i+1). A node costs poly(input)·2^((n−ℓ)/2), so summing both geometric tails around ℓ=log₂(K_i+1) proves the stated bound for listing. This does not assume any separation, margin or common magnitude of nonzero differences.

Complete the supplied directions to a basis. Each coset of their span is a d-dimensional cube; mark its bad edges in the supplied directions using the list. Delete precisely those edges. S is constant on each connected component of the remaining graph. An unaffected coset is connected and contributes its entire size or zero by one score evaluation. To process an affected coset without enumerating it, build the binary prefix trie of bad-edge endpoints. Its leaves partition the cube into singleton endpoints and clean dyadic subcubes, with O(1+d times number of endpoints) leaves. Every edge in each clean subcube remains intact, because none of its vertices is an exceptional endpoint.

For each supplied coordinate bit, XORing that bit sends every dyadic leaf to an equally sized dyadic interval; the images form a second complete partition. Sort the images and sweep their overlaps with the original dyadic leaves. Every overlap identifies adjacency between the two represented original leaves, except for a listed bad edge, which can occur only for two singleton leaves. There are O(number of leaves) such overlaps per coordinate: the two interval partitions have only linearly many boundary points. Union all surviving adjacencies. This reproduces exactly the connected components after deleting the marked edges, including isolated singletons, since each leaf's internal graph was connected and each accepted overlap gives a genuine edge. Sum dyadic sizes in each component and evaluate its score once. Over all affected cosets, the compressed work is poly(n)·(K+1), not a Cartesian product of exceptional regions.

The score can have full Fourier span even with d=n−1 and only two disagreements per direction. For example, take two times the parity of all n bits plus three times the indicator of the zero point, and use a basis for even-weight shifts. Every nontrivial direction in that basis disagrees only at zero and the direction itself. Both the parity (alternating sum of tally thresholds) and point indicator have explicit polynomial-size threshold sums. All Walsh coefficients in this example are nonzero. Thus exact quotient compression alone is not an adequate proxy for small repair cost.

## Verification and scope

Independent adaptive replays verify the one-probe invariant, exact period groups and counts (260 and 105 fixtures), contrasting Walsh solutions with literal shift checks. Sparse repair replay checks 45 circuits, 4,464 literal assignments, 4,880 exact 2D-dominance energies, 584 directed bad edges, 4,413 trie partition overlaps and 136 literal cube components. Lean checks local exact-energy implications only. The algorithmic proofs, geometry dependencies and asymptotic rates are not fully Lean-formalized. No claim of unrestricted THR∘THR SAT, a circuit lower bound, P vs NP, or priority.
