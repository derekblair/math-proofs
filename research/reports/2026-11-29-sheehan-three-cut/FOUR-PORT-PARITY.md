# Four-port cubic gadgets: the exact Hamiltonian parity signatures

Consider a simple connected gadget with four distinct designated ports of degree two, all other vertices of degree three. For each pair ij of ports let A_ij count undirected spanning paths whose endpoints are i and j. For each of the three perfect matchings M on the four ports, let B_M count covers by two vertex-disjoint paths joining the paired ports and using every vertex. Counts identify edge sets, not orientations.

For each partition M=ij|kl one has

    A_ij ≡ A_kl ≡ ∑_{N ≠ M} B_N  (mod 2).

To see this, add two distinguished edges ij and kl, forming a cubic multigraph (existing port edges are not removed; the added edges are separately labeled if parallel). The number of Hamilton cycles containing the added ij is even by [Thomason's parity theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf). A cycle that does not contain the added kl reduces to an ij-spanning path. If it contains kl as well, remove both new edges. What remains is a spanning pair of paths; their matching N must differ from M, since N=M would close two components. Conversely, every such spanning path pair with N≠M closes to a Hamilton cycle through both added edges. Apply the same argument to the added kl.

Consequently the three complementary-pair parities A_01, A_02, A_03 always sum to zero modulo two. A single four-port cubic replacement cannot make all six traversals odd, regardless of what it does on four-port use. In particular, a parity-preserving strategy that requires all six legal degree-two visits to have odd multiplicity and the unwanted double visits to have even multiplicity cannot use a universal cubic four-port gadget of this type. This argument does not rule out restrictions based on a chosen Hamilton cycle, nonlocal gadgets, or abandoning a parity-preserving reduction.

## Sharpness and replay

All eight choices of the three B parities occur in connected simple gadgets on at most ten vertices. `FourPortParity.lean` kernel-checks the eight literal graphs and their exact nine-entry count vectors by enumerating edge subsets, testing vertex degrees and reconstructing connected components. A second, independently written path recursion verified the six single-path counts and three disjoint path-pair counts for every witness (72 equalities). The generic algebraic consequence of the three cubic-completion equalities is Lean-checked; the invocation of the published graph parity theorem and its gluing bijection are proved in writing, not formalized here.

This is a barrier to one proof route for Sheehan's conjecture, not a resolution or a priority claim. The low-defect complementary-factor case sometimes suggested for lollipop exchange (at most two odd components, if two are joined by a Hamilton edge) already appears in [Cameron and Edmonds’s exchange-graph paper](https://www.science.smith.edu/~rhaas/cone/abs/cam-paper.html); no new claim is made for that case.
