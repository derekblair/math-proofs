# Girth at most 68 for cubic Haar graphs of nilpotency class at most eight

**Claim.** Any three distinct ports in any group of nilpotency class at most eight give a cubic Haar graph with a simple even cycle of length at most 68. This needs neither finiteness nor an order restriction. It is an ordinary girth theorem, not a power-of-two bound or a resolution of Erdős–Gyárfás.

## Explicit written proof

Normalize the ports to `1,a,b`: if the ports were `s,t,u`, right-multiply every right-layer label by `s⁻¹`, keeping left labels fixed, so the new ports are `1,t s⁻¹,u s⁻¹`. In a port word on digits 0,1,2, starting at the left layer, evaluate alternating factors `p_i` and `p_i⁻¹`, with ports 0 = 1, 1 = a and 2 = b. Concatenation of even words multiplies their values, and reversing an even word inverts its value. Adjacent equal digits cancel; cyclic deletion of equal endpoints is a cyclic change of start followed by cancellation. Lower-central membership is invariant under these reductions, as well as cyclic rotations or reversal of an even word: an even rotation conjugates the value in the free group, and an odd rotation first inverts both generator assignments by an automorphism, then conjugates. Homomorphisms take each lower-central term into the corresponding term of (G).

Write `γ_i` for the (i)-th lower-central subgroup of the free group on (a,b). The following identities give two words in distinct layers:

| Word | A, B giving the reduced commutator | Lower-central certificate |
|---|---|---|
| P = `0102102021021201202012` | A = `01021020`, B = `010210212012` | A∈γ₂, B∈γ₃, so [A,B]∈γ₅ |
| Q = `0102101201201021012012` | A = `01012010`, B = `01021201201020` | A∈γ₁, B∈γ₃, so [A,B]∈γ₄ |

For the first row, concatenate A B reverse(A) reverse(B), cancel adjacent and cyclic equal ports, then rotate the result 15 places to get P. For the second, reverse the reduced word, then rotate 5 places to get Q. To verify the leaf-layer labels, collect terms in the free class-two quotient as `a^x b^y [a,b]^z`, with `[a,b]=a b a⁻¹ b⁻¹`. Adding `a^e` changes `(x,y,z)` by `(e,0,−e y)`; adding `b^e` changes it by `(0,e,0)`. The four leaf triples in the table's row order are `(0,0,1),(0,0,0),(−1,1,−1),(0,0,0)`. Zero first two coordinates suffice for γ₂ and a zero triple suffices for γ₃ by collection. No Magnus theorem is needed for the written proof.

Consequently `[P,Q]` lies in γ₉, so is trivial in any class-at-most-eight target. It cyclically reduces to the nonempty word

```
20210212012020120102101201201021010210212012020120102102101201021021
```

of length 68, with neighboring ports distinct even across the seam. It gives a cyclically nonbacktracking closed walk in the original Haar graph. Among all nonempty cyclic intervals of this walk with the same initial and final vertex, choose a shortest one. It has no repeated internal vertex and cannot have length one (bipartite graph) or length two (no backtracking in a simple graph). Thus it is a simple even cycle of length at most 68. If the graph has girth greater than 34, the given walk itself is simple: a repeat would divide it into two positive reduced closed walks, each containing a cycle of at least the girth. No assertion that 68 is sharp.

## Reproduction and scope

Run `python3 replay.py`. It checks all explicit rotations, class-two collection coordinates and the final port word; a separate literal integer Magnus expansion independently checks zero coefficients through degree eight and a nonzero degree-nine term. The latter confirms that this particular word does not transfer by the same identity to class nine. Optional `g++ -O3 -std=c++17 search.cpp -o search && ./search 22` reproduces the word search; depth 24 found no improvement in this limited candidate class. Search does not prove optimality.

Dated literature check, December 7, 2026: [Exoo–Jajcay’s nilpotent-voltage bound](https://www.sciencedirect.com/science/article/pii/S0195669810001757), restated in [Jajcay’s slide 61](https://conferences.famnit.upr.si/event/28/attachments/44/180/jajcay.pdf#page=61), specializes to (2(8+1)^2=162) for the three-edge dipole. [Elkasapy's recursion](https://arxiv.org/abs/1610.09725) gives a general short lower-central word method; a local port encoding of its first word found in γ₉ or deeper took 92 edges, not an optimized lower bound for that method. [#66](https://github.com/derekblair/math-proofs/pull/66) covers Haar class seven with ordinary bound 46; [#74](https://github.com/derekblair/math-proofs/pull/74) concerns a different class-eight one-matching bi-Cayley setting. [#319](https://github.com/derekblair/math-proofs/pull/319) is the class-seven lower example, not changed here. The comparison is to the cited bound, not a claim of priority or best known across all literature.

**Verification status.** The universal upper bound is now verified end-to-end in Lean. Cleveland independently reviewed the written argument and certificate at the earlier pinned revision `f4ebd650`; the new Lean proof has not yet received an independent kernel replay. The [separate lower examples](lift/README.md) remain exact computer-assisted results, not Lean-certified. This proof does not establish a universal power-of-two cycle in class eight.

## Lean replay for the universal upper bound

The final statement is `HaarClassEight.any_ports` in [HaarClassEight.lean](HaarClassEight.lean). It has arbitrary group type, three distinct ports, and the ordinary nilpotency hypothesis that the eighth zero-indexed lower-central term is trivial. It proves a simple even cycle of length between 4 and 68 in the actual original-port adjacency relation. The final theorem joins:

- `HaarClassEightWord`: nine literal reduction/coordinate/length/nonbacktracking checks;
- `HaarClassEightClosure`: the general lower-central subgroup bracket inclusion by induction and the three-subgroups lemma in a quotient, explicit layers for the two words, and closure;
- `HaarClassEightGraphGeneric`: reduced closed-walk extraction and port transport, adapted from the earlier class-seven framework. The final theorem discharges its closure premise.

Run `bash verify.sh /path/to/built/mathlib4` with Lean **4.34.1** (build commit `5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` on PATH / in the supplied checkout, respectively. The script compiles all four modules in a clean output directory with `--trust=0 -DwarningAsError=true`. A full clean local replay exited 0. The final `#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]`; there is no `sorry`, custom axiom or `native_decide`. The four formal source hashes and replay-script hash are recorded in [LEAN-SHA256SUMS](LEAN-SHA256SUMS).
