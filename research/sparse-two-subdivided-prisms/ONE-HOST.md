# At ten edges, one unresolved ordinary homomorphism term

The [two subdivided prism algorithms](proof.md), the earlier exact
signed weighted at-most-nine-edge theorem, and the exact ten-edge
census now cover every biconnected ten-edge support except K5.
This is an algorithmic upper-bound classification, not a time
lower bound for K5 or a claim that its complexity is known.

There is also an isolate-free non-biconnected extension. A disconnected
weighted homomorphism count multiplies its component counts. A connected
support that has a cut vertex is a tree of blocks. If it has at most
ten edges and is not itself a block, every block has at most nine edges.
For an attached block, temporarily use independent unary variables at the
attachment role. A block scalar is linear in all those variables; reverse
differentiation of its fixed straight-line weighted arithmetic circuit
returns the full weighted message conditional on the attachment image at
constant-factor overhead. Compute these messages from the leaves to the
root and multiply messages at shared roles. This is the same established
rooting operation as in the earlier block and ear proofs, independent of
the signs or numerical zero patterns of the factors. All relevant host
label domains on nonisolated roles have O(m) support. The finite union of
strict exponents preserves a uniform margin below quadratic for fixed
patterns of at most ten edges, excluding K5.

For ordinary unweighted, non-induced copies, apply the classical
[partition-Möbius formula](https://arxiv.org/abs/1705.01595) to the
injective count, dividing by the source pattern's automorphism order
to obtain ordinary counts. Loop quotients are zero; parallel edges
can be suppressed. Only a quotient support isomorphic to K5 can
have an unaccounted term, and it requires exactly ten source edges.
For every such partition there are exactly five blocks, so all
Möbius coefficients have the same sign. Therefore any such terms
combine to the single nonzero rational coefficient
```
(120 / |Aut(H)|) * sum_{partitions pi with H/pi isomorphic to K5}
                       (-1)^(|V(H)|-5) * product_{B in pi} (|B|-1)!
```
of the ordinary number of five-cliques in the **unchanged host graph**.
Every other term is strictly subquadratic. If there is no K5 quotient,
the whole count is unconditional. If there is one, subtracting the
other terms reduces in both directions with a single count query
on the same original host, plus strict subquadratic overhead.

This scalar equivalence is stated for ordinary weights. Arbitrary signed
factors can induce different weighted K5 factors for different partitions;
there is no claim that they all combine into one ordinary K5 query.
Accounting for isolated vertices separately is not needed here. The
verified census for two-connected ten-edge patterns has 111 entries,
with 110 strict signed homomorphism kernels and 104 strict exact
injective kernels. The other seven all have a K5 quotient, including
K5 itself.

## Exact replay

Use Node and the pinned [P11 catalogue](https://github.com/derekblair/math-proofs/blob/48f479b4797bcf2ecfb1ea0269725f4029f2dd5d/research/sparse-ten-edge-frontier/P11-INV.log):

```sh
set -o pipefail
sha256sum -c SOURCE.sha256
printf '50aa88375cfb411e3331b0f599e11875a965d6ee31abbd090c98351db2a08931  P11-INV.log\n' | sha256sum -c -
(node budget-rim.js && node budget-vertical.js && node control.js && node closure.js P11-INV.log) | diff -u REPLAY.log -
```

This verifies the exact shape-selection arithmetic and literal weighted
contractions in both new algorithms and checks the census closure.
No end-to-end Lean, universal fastest-known claim, or measured
wall-clock advantage is asserted.
