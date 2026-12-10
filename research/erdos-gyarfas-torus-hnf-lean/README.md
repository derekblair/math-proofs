# Lean certificate for the small HNF cases of the hexagonal torus proof

An independent Lean 4.35.0 kernel run passed the exact module
`lean/MathProofs/ErdosGyarfas/TorusHNF.lean` with SHA-256
`b21cddb5b1fa847de60deaf9e9650ec1f54af4c3633da65e37da2a1d63a648aa`.
It checks the entire index-at-most-16 HNF domain (220 triples),
the compatible subset without a nonzero period of norm at most
two (97 triples), the one-to-one witness roster, and every
literal simple eight-cycle. Zero reduction is proved equivalent to
integer-span membership, so `hnf_cycle8_lattice` has a lattice
nonmembership premise rather than a floating-point filter.
The exact reductions use Lean kernel `decide` and do not use
`sorry`, `native_decide`, or an external solver.

From this directory the generator reproduces the certified source:

```sh
python3 generate.py TorusHNF.template \
  ../erdos-gyarfas-arm-cap-reduction/torus-all/WITNESSES.jsonl |
  cmp - ../../lean/MathProofs/ErdosGyarfas/TorusHNF.lean
```

To build from the repository's `lean` directory:

```sh
lake env lean MathProofs/ErdosGyarfas/TorusHNF.lean
```

This is the small-index finite certificate, not a formalization of the
general classification of toroidal caps or of the conformal involution,
and it does not prove the full toroidal theorem in Lean.
