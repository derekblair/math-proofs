# Uniform second-core bounds for short power-of-two cycles

Let G be a finite connected simple cubic graph with a polyhedral
cellular embedding in a closed connected surface of Euler
characteristic χ. Contract the original facial triangles, then
the facial triangles of the first quotient. Let T be the number
of triangles contracted in the second step, b the unmarked
vertices outside those triangles, and N₂ the second quotient
order. The [contraction proof](uniform/CONTRACTION.md) defines
all three local module types and their lift intervals.

If G has none of the simple cycle lengths 4, 8, 16, and 32,
the [all-color incidence model and rational certificates](uniform/PROOF.md)
give the following bounds, with no cap on face degree, edge-width,
original order, or either count:

```
T  ≤ (1117/438)b − (636/73)χ
N₂ ≤ (309197/78681)b − (311090/26227)χ.
```

All three colors use their actual long-face wildcard incidence.
The independent checker verifies the coefficient of every
face, star, and tail column, including synthetic stars with
nonzero long-face incidences, the pair tests and family cuts,
and the signed Euler parameter. The finite windows follow
from the bound rather than being extra assumptions.

The [first integer pilot](pilot/PROOF.md) and
[monochromatic/special-corner extension](mono/PROOF.md) together
force a 4-, 8-, 16-, or 32-cycle on the real projective plane for
**b ≤ 9**, and on either surface of Euler characteristic zero
(torus or Klein bottle) for **b ≤ 6**. The projective pilot
also uses the pinned nine-unmarked result to exclude the
specified low-triangle cases.

Run `bash replay.sh` with Python 3 and GNU coreutils. The
large integer certificates are archived in checksum-verified
ASCII chunks; their visible proof copies link to the same
main geometry. Verification needs only exact integer and
rational arithmetic. The geometric proofs are written rather
than Lean-formalized; this is not an unrestricted solution.

The [Lean supplement](lean/README.md) verifies abstract finite rational
certificate soundness and an optional Boolean checker in Std. This is
not a Lean check of the graph encoding or the numerical tables above.
