# Complete nine-unmarked projective-plane subclass

**Theorem.** Let G be a finite connected simple cubic graph with a
polyhedral cellular embedding in the real projective plane. If at most
nine of its vertices lie outside its facial triangles, then G contains
a simple cycle of length 4, 8, or 16. There is no bound on the total
order of G. This is not the unrestricted Erdős–Gyárfás conjecture.

The [previous complete packet](../erdos-gyarfas-projective-eight-unmarked-complete/README.md)
covers at most eight. For exactly nine, take the same
[pinned facial-triangle contraction and lift](https://github.com/derekblair/math-proofs/blob/0384d69ad73881eb14eb6ebfa4b9dd13dfd42985/research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md).
Under the contrary assumption, each remaining facial triangle has
one unmarked vertex and these triangles are disjoint. The following
cases are exhaustive for the number T of quotient facial triangles:

- [T=0](t-zero-one/T0.md), including the square branches and the
  equality obstruction in the dual, and the [three-square case](t-zero-one/Q3.md).
- [T=1](t-zero-one/PROOF.md), with the [one-square supplement](t-zero-one/Q1.md).
- **T=2:** [positive square count](t-two/SQUARE.md) and [no squares](t-two/NO-SQUARE.md),
  with a [separate complete argument](t-two-independent/PROOF.md).
- [T=3](t-three-or-more/PROOF.md), [T=4](t-three-or-more/FOUR.md),
  [T≥5](t-three-or-more/RICH.md). Shared [incidence](t-three-or-more/PORTS.md)
  and [long-face budget](t-three-or-more/ENVELOPE.md) methods are supplied.

Run `bash replay.sh` to verify file digests and replicate all the
exact interval, overlap and degree-count controls. The local disk
and embedding arguments are written proofs, not a finite search of
all embeddings, and not Lean verified end to end.
