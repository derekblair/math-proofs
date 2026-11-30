# Cap-free second-core bounds for short power-of-two cycles

Consider a finite connected simple cubic graph with a polyhedral
cellular embedding in a closed connected surface. Contract its original
facial triangles, then the facial triangles of the resulting graph.
Let b be the unmarked vertices outside those first-quotient triangles,
T the number of those triangles, N₂ the second quotient order, and χ
the Euler characteristic. The geometry and precise markers are in
[the contraction proof](families/CONTRACTION.md).

If the original graph has no simple cycle of length 4, 8, 16 or 32,
[incompatible facial families](families/PROOF.md) and exact rational
certificates give, for arbitrary χ,
```
T  ≤ (311/185)b − (144/17)χ
N₂ ≤ (16407/4448)b − (31495/3336)χ.
```
There is no assumed cap on original order, face degree, edge-width,
or either T or b. For comparison and alternate objectives, the
[independent typed endpoint inequalities](typed/TYPED.md) provide
further exact bounds using a different contact relaxation.

The [integer pilot](pilot/PROOF.md) then forces a target length
on the real projective plane for b≤8, and on either χ=0 surface
(torus or Klein bottle) for b≤5. Its finite order windows are
consequences of the uniform bound, not additional hypotheses.
The b=8 projective case uses the separate nine-unmarked theorem,
which is pinned explicitly in the pilot proof.

Run `bash replay.sh` with Python 3 and GNU coreutils. Discovery
used optimization, but verification checks each certificate by
exact integer/rational arithmetic only. The geometric reductions
are written proofs, not formalized end to end in Lean. This does
not settle the unrestricted Erdős–Gyárfás conjecture.
