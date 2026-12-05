# Restricted polar rank six allows at most seventeen singleton locations

In the same 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional minimum span of restricted polar rank six
cannot have nineteen singleton locations. The
[earlier ceiling](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-EXCLUSION.md)
was nineteen. This is a written reduction with exact external
checks, not an end-to-end Lean theorem or a solution of the
original open problem.

The [four-cell exterior](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-FOUR-CELL-EXCLUSION.md)
is excluded, so the six nonorigin outside singletons form an
affine circuit of dimension four. The projected origin is a
singleton. The
[six-circuit digit result](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-SIX-CIRCUIT-DIGIT.md)
forces a common digit in each pair of lifted frequencies, weight
56 for the restricted quadratic, and 3, 5, or 7 outside
doubletons. The moment equations force exactly nine occurrences
of the value one in the nonzero spectrum. The
[three-doubleton case](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-THREE-OUTSIDE-EXCLUSION.md)
is already excluded.

## Counting the forced ones

On tangent frequencies let $q$ be the rank-six quadratic, of
weight 28, so its sign sum is 8. Let $p$ be the parity of half
the cut size of the outside six-point circuit. It is quadratic
of polar rank four: in affine circuit coordinates the polar
matrix on the four-dimensional direction space has zero
diagonal and every off-diagonal entry one. Translation can add
a linear term to $p$.

For $d$ outside doubletons let $m$ be their XOR and put
\[
   G(y)=p(y)+m\cdot y + (3+d)/2 \pmod 2.
\]
For a nonzero tangent frequency of digit zero, the paired
palette forces exactly one occurrence of the value one iff
$G(y)=1$. This follows by dividing the outside half-difference
by four when the exterior plane contains the origin, or by
subtracting one and dividing the outside half-sum by four
otherwise. The remaining possible pairs contribute zero or
two ones. The count of $q=0,G=1$ over all tangent frequencies is
\[
 N=\bigl(72-W(G)-W(q+G)\bigr)/4,
 \qquad W(g)=\sum_y(-1)^{g(y)}.
\]

## Five outside doubletons

The radical partner of the zero frequency contributes one
occurrence of the value one and $G(0)=0$, so $N\le8$.
Since $G$ has polar rank four, $W(G)\le16$. The polar rank
of $q+G$ is at least two, so $W(q+G)\le32$. Thus the only
possibility is $W(G)=16$, $W(q+G)=32$. The latter function
vanishes at zero and is a product of two independent linear
forms. For each of the three normalized circuit placements,
the first equality leaves ten values of $m$. Enumerate
the first four outside doubletons in sorted order and force
the fifth by XOR. Enumerate all products of two independent
linear forms, then test the exact outside palette with the
resulting $q$. The three searches check 716,700, 654,846
and 654,930 quadruple-plus-XOR choices of five sites.
Of these 161,280, 145,152 and 147,840 pass the pointwise
outer ranges; none has a compatible quadratic and paired count.

## Seven outside doubletons

The outside doubletons have full linear rank. When the
exterior plane contains the origin this follows directly:
a nonzero annihilator frequency would give $W_D=7$, and
the outside circuit transform is at least $-2$ after
normalizing it to contain tangent zero. The half-difference
could not then be at most eight.

When the exterior plane omits the origin, a nonzero
annihilator point $z$ of the doubletons must give outside
singleton transform $-5$ (otherwise the paired mean
exceeds nine). Thus $z$ annihilates the circuit directions
and has negative character on its translate. The
annihilator has dimension at most one. If its dimension
is one, paired frequencies $y,y+z$ have singleton
transforms summing to two and identical doubleton transforms.
Away from the zero coset this forbids evaluation weights
1, 6, and 7 in the binary rank-five evaluation code of
the seven doubletons: the corresponding high positive
or negative means cannot both lie in $[-7,9]$.
A two-row parity check then has all nonzero columns
(no unit words). Its total column sum $t$ is nonzero
(no all-one word), and no column equals $t$ (no
complement-of-unit word). Hence the other two nonzero
column types must each occur an odd number of times
to sum to $t$. This contradicts their total count seven.

Normalize the full-rank seven-point set by a linear map
to the six coordinate vectors and the sum of a subset of
them; the unique relation has size 3 through 7 because
the sites are distinct and avoid the origin. Enumerate the
651 linear four-flats, their translates, and their
448 relative six-circuits. For each compatible circuit
solve the forced binary quadratic equations and check the
paired count (here $G(0)=1$ and the radical partner
is not a value-one direction). Exactly 1,260 triples of
circuit, relation type, and quadratic survive the outside
constraints. Every one forces all nine ones among the
nonzero tangent pairs.

Actual permutations of the seven doubletons that preserve
their unique relation induce linear basis changes. Acting
dually on the quadratic words gives eleven joint
circuit/quadratic representatives. The inner sheet now has
only singletons. Its needed Walsh menus are the complementary
half-sum or half-difference, with the pair $(1,1)$ forbidden
because all nine ones are already forced. Split into four
sixteen-frequency blocks and invert each menu exactly.
For each physical four-site fiber all four row values must
come from weights in $\{0,1\}$. No inner set survives.

## Replay

The [source archive](w136-rank7-r6-nineteen-final-circuit-1144.tar.gz.b64)
reproduces the five- and seven-doubleton searches and the
eleven inner inversions using Python 3 and C++20.
The [fresh terminal](w136-rank7-r6-nineteen-final-circuit-1144-terminal.log)
records the exact census and hash checks.
