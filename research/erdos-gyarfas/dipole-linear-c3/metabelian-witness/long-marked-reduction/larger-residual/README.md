# All residual marked quotient orders 19 through 27

These 14 additional palette orbits exhaust the marked quotients of
orders 19–27 not already handled by the [finite census](../census/README.md).
Together with the earlier proofs, this gives a power-of-two simple
cycle for every simple finite nonregular metabelian dipole Schreier
cover of marked quotient order at least 19. The order-one theorem is
separate. Unresolved cases now live in 19 palette orbits of orders 2–18.

* [Eleven handcuff cases](PROOF-HANDCUFF.md): independent checker for
  55 simple balanced contours and 176 disjoint-petal bridges. These
  prove a dyadic cycle of length at most 64.
* [Three equal-displacement theta cases](PROOF-THETA.md): independent
  checker for three internally disjoint length-16 arms in each
  marked quotient. Contraction is a regular abelian dipole on the
  fiber or gives a direct C32. This proves existence, with no
  asserted uniform cutoff of 64 for those three cases.

A palette change is a permutation of the three matchings followed
by translating the right side so the new identity is literal. All
six induced coordinate transforms are checked. For each ordered
new marking X,Y, its HNF has first entry a'=ord(X), d'=|B|/a'
and b' the unique integer in [0,a') with b'X+d'Y=0. This enumerates
the same kernels after changing markings; taking the smallest
HNF deduplicates the six-palette orbit without identifying any
other cases. This appendix's remaining 19 cases are listed in REMAINING.log.
The [companion](../weak-theta/README.md) proves seven more directly
and reduces the smallest-counterexample geometry to six cases.
The joint checker cross-compares its canonical list, confirms the
seven additional cases are distinct, and leaves 12 unconditional
residual cases of orders at most 9. It does not conflate unconditional
closure with the six-case minimum-counterexample reduction.

Run `sh replay.sh` (Python 3 standard library). These are exact
geometry checks and written mathematical reductions, not
end-to-end Lean proofs, and not the unrestricted Erdős–Gyárfás result.
