# Three-cut switching barriers and restricted results around Sheehan's conjecture

This draft concerns marked Hamilton-cycle switches in explicitly Hamilton-decomposed simple quartic graphs. It is not a proof or counterexample to Sheehan’s conjecture.

- [Research report](sheehan-three-cut-signature-barrier.md): exact signature-preservation obstructions, a special triangle/parallel-edge parity argument, and a conditional mark-preserving rotation expansion bound.
- The runnable checks enumerate literal finite examples. The two JavaScript replays use Node.js; the C++ companions use a C++17 compiler. Large exact k=11 scans are not quick smoke tests.
- Results about three adjacent marks are counterexamples only to the stated strengthened marked condition. The disjoint-mark switching claim is not resolved, and these artifacts are not Lean proofs. No priority claim.

- [Sharp linear fixed-path exchange barrier](sheehan-both-long-linear-exchange.md): in a both-long family, the nearest different marked path with the same fixed endpoints needs `(k+3)/4` new edges. This does not obstruct switching endpoints. The companion replays cover exact attaining constructions and a local parity counterexample.

- [A three-mark theorem across a four-edge cut](sheehan-four-cut-triple-transition.md) proves an exact replacement for one mark inside each arm plus one marked cut edge. A separate [aligned-parity theorem](sheehan-four-cut-aligned.md) handles an unbounded two-plus-one subclass, and a finite exact census handles all arms through order ten. The general case remains open.

- [Eight-port completion parity barrier](sheehan-eight-port-parity-barrier.md): gives a finite certificate that even all 1,260 pair-parity constraints on the enlarged port boundary do not by themselves force the missing splice. This is a limitation of the relaxation, not a graph counterexample.

- [Bipartite marking and endpoint transfer](sheehan-bipartite-forced-endpoint-transfer.md): an unbounded degree-pruning condition gives either a second fixed-endpoint marked path or a marked path to an eligible cut port. Literal fixture, not a counterexample or general cut resolution.

- [Coincident-port four cuts](sheehan-four-cut-repeated-ports.md): the one-mark per side plus cut-mark theorem no longer requires distinct ports. Also an unbounded aligned coincident-port two-plus-one class. Two exact fixtures show that switching the endpoint pair can be necessary; the finite counts are Lean checked.

- [Nonaligned repeated ports](sheehan-four-cut-nonaligned-repeat.md): unbounded transfers with the same repeated red label, or the same repeated blue label when a mark touches the double-mark repeat (plus a guarded bipartite class). Two exact Lean-checked fixtures and an independent arm census through order ten. The unrestricted same-blue case remains open.

- [The shared-blue residual](sheehan-shared-blue-core-barrier.md): a marked internal Hamilton is necessary for a remaining obstruction, resolving arms without one. A literal twelve-vertex, Lean-checked example shows that requiring the alternate to have a Hamiltonian complement is false even in this shape.

- [Size-free eight-cut rectangle criteria](sheehan-eight-alternating-rectangles.md): certain signed or interlaced one-shore alternatives guarantee another Hamilton cycle preserving all eight crossings. Includes an infinite odd-shore family, 60 exact literal graph replays, and Lean checks of the finite switches. The general conjecture remains open.

## Limits of the domination proof strategy

[Explicit weak and strong domination obstructions](DOMINATION-METHOD-OBSTRUCTIONS.md) hold even with a visible second Hamilton cycle. These are not Sheehan counterexamples. The [degree-16 conditional theorem and load barrier](HARRIS-DEGREE-16.md) extend the recent Harris method only with a stated neighborhood condition. Lean checks the finite block or path conditions and exact numerical constants, not the full conjecture. Run `check-domination.sh /path/to/math-proofs` for the exact replays.
