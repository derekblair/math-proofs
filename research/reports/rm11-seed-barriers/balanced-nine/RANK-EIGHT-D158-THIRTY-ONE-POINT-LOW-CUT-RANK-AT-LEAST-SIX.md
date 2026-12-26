# Zero signed mass rules out the remaining low-rank cuts

In the 31-point, affine-rank-eight, weight-136, half-distance-158
reduction of [Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a minimum cut of eight or nine now requires short tangent rank at
least six. The [earlier signed mass check](RANK-EIGHT-D158-THIRTY-ONE-POINT-LOW-CUT-SIGNED-MASS.md)
eliminated rank three at cut eight and rank four at cut nine. Still
smaller ranks cannot contain the requisite distinct short points.
The rank-six and rank-seven cuts are not eliminated here.

## A zero-mass obstruction

Use the signed corrections $f$, their unnormalized transform $T=Hf$,
the centered row $A$, and the phase sign row $s$ from the prior
reduction. The signed pin condition makes each term of
$B=\langle f,Hs\rangle$ either 0 or 16. If $B=0$, every correction
site therefore lies outside the affine hyperplane supporting $Hs$.
Write that hyperplane as $x\cdot z=h$, with $z$ the nonzero radical
of the rank-six phase. Walsh inversion gives
$s(y+z)=(-1)^h s(y)$ and $T(y+z)=(-1)^{1-h}T(y)$.

If $A(y)=A(y+z)=0$, the palette infers $s$ from $-3T$ at both
frequencies. The palette and its negation are disjoint, so its
inferred sign changes by the same factor as $T$. This contradicts
the required sign change for $s$. Thus zero mass is impossible
whenever there is a radical pair on which both centered entries
vanish. At short tangent rank at most five, $A$ is supported in
a subspace of size at most 32 of the 128 frequencies; that subspace
and its translate together cover at most 64, proving such a pair
exists for every radical.

## Exhaustive projected count check

The signed intake and relaxed moment test leave one rank-four
class at cut eight, four rank-five classes at cut eight, and three
rank-five classes at cut nine. In all eight classes the only
remaining local correction count is 12, the whole global budget.
Every correction is therefore ordinary (its site has nonzero
centered value and the correction has that sign).

In each spatial fibre assign a count from zero through its
capacity, with total 12. The Walsh coefficients on the short
tangent frequency space are determined by these counts; the
energy outside that space then forces the unique possible number
of high-square entries. The enumeration uses the necessarily
constant residue $T(y)=2\bmod 4$ on the tangent frequencies
(all entries of $A$ are divisible by four here). The residue is
equivalent to two constraints: the XOR of all odd-count fibres
vanishes and the total count of corrections on negative fibres
is odd. Indeed, the difference of two character evaluations is
twice the signed counts where their character values differ.
Enumerate the odd-count set first, then every bounded even
allocation. This covers 6,612,106 count vectors before the
palette and signed-mass checks.

Exactly 1,592 vectors pass the mass requirement with $B=0$ and
are eliminated by the empty-pair argument. There is one vector
with positive mass ($B=32$, cut nine, rank five, chart 1).
It gives phase exponent $1+y_3+y_4$ on the five-dimensional
tangent frequency subspace. A rank-zero polar form there can
gain at most four in rank across the two extra coordinates
(each adjoining basis coordinate adds at most two). It cannot
extend to the required rank-six phase. There are no other
mass-compatible count vectors.

The rank-four conclusion also has two independent lift checks:
57,344 direct physical placements and a 256-placement check at
a normalized transverse radical. In the normalized check all 64
palette survivors have polar rank two. The zero-mass proof does
not rely on either lift check.

## Reproduction and verification scope

Decode [the source archive](min89-fibre-replay.tar.gz.b64) with
base64, verify its compressed SHA-256
**6def657cc330c2915a9b50ba097b9d7f017807f8481fcd5dc1f53afe4a69df78**,
and run replay.sh in a fresh extracted copy. It regenerates the
473 moment scopes, the signed classes and the exact count audit.

Lean 4.34.1 verifies the algebraic zero-mass pointwise implication,
the incompatibility of the opposite phase factors, and the affine
phase check on all 32 frequencies in the lone positive-mass row.
The chart classification, count-vector exhaustiveness, and
reduction from the original Boolean-function problem are not
end-to-end Lean. The original balanced nonlinearity-242 problem
remains open.
