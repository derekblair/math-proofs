# Three-cut switching barriers and restricted results around Sheehan's conjecture

This draft concerns marked Hamilton-cycle switches in explicitly Hamilton-decomposed simple quartic graphs. It is not a proof or counterexample to Sheehan’s conjecture.

- [Research report](sheehan-three-cut-signature-barrier.md): exact signature-preservation obstructions, a special triangle/parallel-edge parity argument, and a conditional mark-preserving rotation expansion bound.
- The runnable checks enumerate literal finite examples. The two JavaScript replays use Node.js; the C++ companions use a C++17 compiler. Large exact k=11 scans are not quick smoke tests.
- Results about three adjacent marks are counterexamples only to the stated strengthened marked condition. The disjoint-mark switching claim is not resolved, and these artifacts are not Lean proofs. No priority claim.

- [Sharp linear fixed-path exchange barrier](sheehan-both-long-linear-exchange.md): in a both-long family, the nearest different marked path with the same fixed endpoints needs `(k+3)/4` new edges. This does not obstruct switching endpoints. The companion replays cover exact attaining constructions and a local parity counterexample.

- [A three-mark theorem across a four-edge cut](sheehan-four-cut-triple-transition.md) proves an exact replacement for one mark inside each arm plus one marked cut edge. The distinct-port two-plus-one internal case is verified only for arms of order at most ten, and the general problem remains open.
