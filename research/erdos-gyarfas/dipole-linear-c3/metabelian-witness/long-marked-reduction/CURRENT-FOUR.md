# Current minimum-order counterexample frontier

The [weak theta reduction](weak-theta/README.md) reduced any least-order counterexample among proper finite metabelian Schreier dipole covers to six marked quotients. The [order-six C2×C3 theorem](order-six/PROOF.md) and the [order-seven Heawood theorem](order-seven/PROOF.md) now exclude those two markings unconditionally. Only four cases remain for a least-order counterexample: HNF triples (a,b,d) = (1,0,2), (2,0,2), (2,1,2), and (5,1,1).

This does not prove all other marked quotient types unconditionally: the weak theta argument for some of them is a strict-cardinality descent. It also does not prove the unrestricted Erdős–Gyárfás conjecture.

The Heawood bound 32 for odd fibers is sharp in this exact marked class, by the [independently checked 5,614-vertex example](order-seven/sharp-401/PROOF.md). This is not an order-minimality claim. The order-two chart here is [only a partial branch](order-two-partial/README.md): the repeated mark acts trivially on the odd shadow, or the two commuting comparisons apply there. Both closed cases and the partial branch have written graph reductions and exact source replay, not end-to-end Lean.
