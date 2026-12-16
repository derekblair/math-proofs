# Lean certificate for the nine norm-three wrap paths

`lean/MathProofs/ErdosGyarfas/TorusWrap.lean` with SHA-256
`b802cfc7949786fae11f1a4e25d5f3dc1a0c8e450a391d9b5db0127529400008`
passed an independent kernel run on Lean 4.35.0. The exact
source exhausts the nine sign-normalized norm-three period
vectors, checks the distinct roster and every path's eight edges
and nine distinct vertices, and checks that the only same-color
pair differing by ±period is the endpoint pair. There is no
`sorryAx` or `native_decide`. The witness statements depend
only on the usual `propext`, `Classical.choice`, and `Quot.sound`.

Reproduce the source from this directory:

```sh
python3 generate.py TorusWrap.template \
  ../erdos-gyarfas-arm-cap-reduction/torus-all/WITNESSES.jsonl |
  cmp - ../../lean/MathProofs/ErdosGyarfas/TorusWrap.lean
```

Run `lake env lean MathProofs/ErdosGyarfas/TorusWrap.lean` from
the repository's `lean` directory. This does not prove the
geometric reduction to this wrap case or the full torus theorem.
