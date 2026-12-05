# Complete eight-unmarked projective-plane subclass

**Theorem.** Every finite connected simple cubic graph with a polyhedral
cellular embedding in the real projective plane and exactly eight vertices
outside its facial triangles has a simple cycle of length 4, 8, or 16.

Under the contrary assumption, contract all original facial triangles as in
the [pinned contraction and lift](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md).
Each quotient facial triangle has exactly one unmarked vertex, and these
quotient triangles are pairwise vertex-disjoint. Thus the number T of
quotient triangles is covered by the following partition:

- [T=0](../erdos-gyarfas-projective-eight-unmarked-partial/eg-projective-eight-unmarked-zero-triangle.md).
- [T=1](one/PROOF.md), with separate disposition of zero, one, or two square faces.
- [T=2](two/PROOF.md), with a [second argument](independent-two/PROOF.md)
  via a tighter incidence bound in the zero-square case.
- [T=3](../erdos-gyarfas-projective-eight-unmarked-partial/THREE.md).
- [T=4](../erdos-gyarfas-projective-eight-unmarked-partial/eg-projective-eight-unmarked-four-triangles.md)
  and [T≥5](../erdos-gyarfas-projective-eight-unmarked-partial/eg-projective-eight-unmarked-five-triangles.md).

With the previous at-most-seven result, this gives at most eight vertices
outside original facial triangles in this projective-plane subclass, with
no bound on the number of original vertices. This is a written structural
proof with exact arithmetic controls, not end-to-end Lean verification and
not a solution of the unrestricted Erdős–Gyárfás conjecture.

Run `bash replay.sh` to verify this packet and replay its three exact
controls, then replay the earlier sibling packets. Requires Python 3,
Node.js, and GNU coreutils.
