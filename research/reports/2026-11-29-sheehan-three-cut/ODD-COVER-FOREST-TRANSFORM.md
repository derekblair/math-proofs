# A forest-contraction transform for odd-cover cycle parity

2026-12-03. This gives an exact algebraic form of the full family of odd-cover queries used for the Sheehan track, refined by the joint use of arbitrary marked edges. It is not a second Hamilton-cycle theorem.

Take a loopless finite graph with labelled edges partitioned into fixed edges A and optional edges B, and a distinguished e in A. For S⊆B, let F(S) be the polynomial over F₂ with one square-free monomial in variables for A per simple cycle through e of A∪S that visits every odd-degree vertex of A∪S. The monomial records exactly the fixed edges used. Include cycles of length two for parallel edges; use a length-one cycle for a loop in a contracted multigraph.

Write F(S)=Σ_{U⊆S} P(U) by Boolean Möbius inversion. Then:

* If U has a cycle, P(U)=0 even with every fixed edge tracked.
* If U is a forest (isolated vertices included), P(U) is exactly the fixed-edge monomial sum of cycles through e covering every odd-degree vertex of the labelled quotient (A∪U)/U. Retain loops and parallels from A. Equivalently, the contributing original cycles traverse each tree component of U at most once, along its unique relevant path; a disjoint tree is permitted only if its number of vertices odd in the fixed graph A is even.

In particular, this is simultaneous for all constraints on which marked fixed edges occur, not just a specialization where every monomial is set to one.

## Proof

Fix a candidate cycle C through e. It contributes nothing to P(U)=Σ_{S⊆U}F(S) if B(C) is not contained in U. Otherwise its multiplicity is the parity of the number of choices of the bits on U−B(C) satisfying the prescribed degree equations on V−V(C). Over F₂ the equations use the unsigned vertex-edge incidence matrix restricted to these outside rows; the target at an outside vertex is exactly its degree parity in A. For an affine binary system the number of solutions is odd precisely when the system is consistent and the kernel is trivial.

Identify all vertices of C to one root in the graph on U−B(C). The restricted matrix is its incidence matrix with the root row deleted. Its kernel is the binary cycle space: the dropped equation is redundant in the homogeneous system, since every edge contributes twice; this also handles loops and parallel edges. Thus all terms vanish separately if U is cyclic. Indeed a simple cycle of U cannot be entirely contained in B(C), since C itself contains e in A. The nonempty set of its edges outside B(C) has even incidences at every outside row and witnesses a nonzero kernel.

For U a forest, the rooted contraction of the unused edges has a cycle exactly when some unused tree path with ends on C has no other C vertex internally (including a single unused chord between C vertices). This is equivalent to failure of the condition that the edges of C lying in each tree connect all C vertices in that tree. In the kernel-free case, components touching the root have no compatibility condition: orient the trees away from the root and solve by eliminating leaves. Each other tree has the one compatibility equation that the total fixed degree parity is zero, with the same leaf elimination proving sufficiency. The odd-degree vertices in the quotient are precisely the tree components with odd total fixed degree parity.

Every tree met by a contributing C therefore contributes exactly one path, possibly a singleton. Contracting these segments produces a simple quotient cycle through e, and every such quotient cycle has a unique lift by the tree path between its two labelled ports, even for a quotient loop. The monomial using fixed edges is unchanged. This proves the claimed polynomial identity.

## Consequences and limits

* For unweighted counts, [Cameron–Thomassen](https://doi.org/10.1016/j.jctb.2019.12.003) gives parity one for a forest U exactly when every component of U has even fixed parity. The loop-root case follows directly: the only cycle through the loop is that loop, and the total number of odd vertices is even. Consequently the Möbius transformation of the unmarked identity identifies degrees with the usual binary incidence constraints, rather than giving independent additional Hamiltonian equations.
* In the Sheehan setting with A the red Hamilton cycle and B the blue two-factor, a nonzero coefficient can only index a forest of blue paths. The Hamilton and non-Hamilton contributions do not separate: a quotient cycle is allowed to miss an entire path, or to use a strict subpath between its two ports. For a candidate blue cut leaving one path per blue component, the transform counts cycles in the red component quotient with labelled ports, which explains the missing coverage information. Marked weights retain the joint red edge uses but do not automatically repair this loss. Any proposed general criterion must show that its quotient cycles have port-to-port paths covering all original vertices, or otherwise lift them to spanning cycles.
* No reliance on the parity theorem is needed for the polynomial transform itself. It is only cited for the unweighted specialization.

Run `node check-odd-cover-forest-transform.js` for the exact independent small-graph replay. It enumerates cycles before applying Boolean Möbius inversion to literal odd-cover evaluations, and separately contracts all forests and enumerates quotient cycles by edge label. 600 graphs, 14,670 optional-set coefficients and 1,136,828 marked-monomial coefficient comparisons; 2,982 cyclic sets, 2,727 quotient loops and 572 bases with odd vertices. There are 2,453 quotient profiles carrying red-edge information beyond the unmarked specialization. Written proof and replay only; general Lean work and full Sheehan remain open. The source check was a hosted literature search, not an actual Google priority check.
