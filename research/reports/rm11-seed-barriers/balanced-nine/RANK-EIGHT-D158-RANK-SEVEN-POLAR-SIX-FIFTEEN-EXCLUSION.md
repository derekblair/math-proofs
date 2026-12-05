# The polar-rank-six branch has at most thirteen singletons

In the seven-dimensional minimum-span, restricted-polar-rank-six
branch of the 33-site, minimum-cut-twelve, weight-136,
rank-eight, half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the singleton ceiling decreases from fifteen to thirteen.
This is a written reduction using earlier exact replays,
not an end-to-end Lean result or a resolution of the original problem.

At fifteen singletons there are nine doubletons. The moment
equations are $4v=156+16n_0-3g_0$, so restricted weight
$g_0\in\{56,64,72\}$ must equal 56, and the origin must be
occupied. The two possibilities are $n_0=1,v=1$ and
$n_0=2,v=5$. In particular the radical digit is zero, and the
tangent quadratic $q$ is nondegenerate and has $W(q)=8$.

Use the [same signed exterior](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-TWENTY-ONE-COSPECTRAL-FLATS.md)
$S=(X+\delta_0)|_{\overline C}$. Its tangent spectrum lies
in $\{0,\pm4\}$. The origin cannot be an exterior coefficient
2: paying 64 excess energy at the origin and 112 for the
other fourteen singletons leaves room for at most two outside
unit cells. One would give odd transform values, zero would
give constant 2, and two distinct ones can be made to cancel
at a frequency, also giving 2. The other coefficients are
units or zero. The energy bound permits at most ten unit
cells; a doubleton origin inside $C$ permits at most nine,
and a doubleton origin outside $C$ permits at most eight
(including the origin cell itself). By parity and the
magnitude-four requirement the allowed supports are
0, 4, 6, 8, 10.

## Zero to eight unit cells

If the support is empty, there are no outside singletons
except possibly the cancelled origin singleton. For a plane
through zero, the unsigned value at the radical partner
is $33-4d$, where $d$ is the outside doubleton count; for
a plane away from zero it is $-31+4d$. In the digit-zero
palette and with at most nine doubletons, only $d=6,8$
are possible. For $d=6$ the earlier affine-span obstruction
applies, and for $d=8$ the earlier annihilator argument
forces $q$ to vanish at a dual basis and its pairwise sums.
Both contradict the required tangent data.

With four unit cells, the radical and paired constraints in the
[seventeen-singleton exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-SEVENTEEN-OUTSIDE-LOW-WEIGHT.md)
are unchanged. Indeed the radical expressions use only
total mass 33 and the outside weighted count. The ordinary
placements force fifteen value-one entries. If the exterior
plane omits the origin and zero is a doubleton, the exceptional
seven-doubleton search has no compatible tangent quadratic,
and the five-doubleton search forces at least thirteen ones.
Both exceed five.

For six unit cells the ordinary placements have the same
outside menus and radical expressions as in the
[six-cell exclusion at seventeen](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-SEVENTEEN-SIX-CELL-EXCLUSION.md).
The needed budgets one and five were both excluded there by
outside constraints alone. In the exceptional placement the
origin is a doubleton; removing it gives the nineteen-
singleton outside half-difference menus with counts $3,5,7$,
possibly translated, and with one added to get the new means.
Count five gives no candidates. Every compatible count-three
or count-seven profile already forces nine ones in the nonzero
tangent pairs, by the [exact outside replays](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-EXCLUSION.md).
Thus the smaller budget of five cannot occur.

For eight cells, when the origin is inside $C$ or is a
cancelled outside singleton, the
[eight-cell replay](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-SEVENTEEN-EXCLUSION.md)
has the same outside data, radical formulas, and tangent
quadratic type. Its necessary bound is at most five ones,
so it also covers the smaller budget of one. Otherwise zero
is an outside doubleton, and belongs to the eight-cell
support $A$ of $S$. Put $D'=D\setminus\{0\}$ and
$e=|D'|$. The nonzero radical value is $-15+4e$, hence
$e=2,4,6$. The outside mean at a nonzero tangent frequency is
$W_A-1+2(W_{D'}+1)=1+W_A+2W_{D'}$.
These are exactly the eight-cell palettes of the replay.
For the necessary conditions we may forget the marked origin
of $A$: translating $A,D'$ together only negates some
values of $W_A+2W_{D'}$, and the allowed centered palettes
and forced-one counts are unchanged. Thus the three affine
representatives from that replay suffice. No pair survives.

## Ten unit cells

Ten cells saturate the energy, so zero is a singleton with
negative sign. There are ten other outside singletons $A$
and four inside. In particular $v=1$. All $W_S$ values are
multiples of four, so $A$ has XOR zero and its signing has
odd negative parity. The odd coset of the affine evaluation
code induced by the signing contains no unit vector: that
would give a tangent value of magnitude eight.

The affine rank of $A$ is at most five. Otherwise the affine
evaluation code would have dimension seven. Take a
three-row parity-check matrix whose first row is all ones,
which is possible since $A$ has XOR zero. The odd coset
syndrome would be one of four columns with leading one,
but none of the actual columns has that syndrome, by the
absence of unit vectors in the coset. Exactly three column
types must occur to achieve rank three. Each of these
three distinct points in the two-dimensional affine space
of possible lower column bits can be isolated by an affine
linear functional on that space. So each type has
multiplicity at least four: otherwise the isolating dual
codeword would have weight below four. Indeed the dual
code has only even weights (the affine evaluation code
contains the all-ones word), and no weight two since the
sites of $A$ are distinct. This would require twelve cells.

Set $p(y)=(10-W_A(y))/4\bmod2$; its polar matrix is the
binary Gram matrix $\sum_{a\in A} aa^{\mathsf T}$, since each
evaluation word is even. Its rank is at most four because the
matrix is alternating and the affine rank is at most five
(translation does not change this matrix, by even size and
zero XOR). The rank is nonzero. Otherwise the affine
evaluation code would be self-orthogonal and would have
dimension at most five, so $A$ would have affine rank at
most four. Ten distinct points require at least rank four.
Their complement in the resulting affine four-cube is a
six-point XOR-zero circuit. Such a circuit normalizes to
$0,e_1,e_2,e_3,e_4,e_1+e_2+e_3+e_4$, of Gram matrix
$I+J$ of rank four. The whole cube has zero Gram matrix,
so $A$ cannot have zero Gram matrix.

With $d$ outside doubletons the nonzero radical value is
$13-4d$ or $-11+4d$, so $d\in\{1,3,5\}$.
On all nonzero tangent pairs the centered outside value is
$T=W_A+2W_D$, with the same palettes as at eight cells.
Put $G=p+(\bigoplus D)\cdot y+(5+d)/2\bmod2$.
The total number of $G=1,q=0$ frequencies, including zero,
is $(72-W(G)-W(q+G))/4$.
At $d=3$ the radical partner contributes one and $G(0)=0$,
so that total must be zero. At $d=1,5$ the partner is not
one, $G(0)=1$, and the total is at most two. Both require
a Walsh sum of at least 64. But $G$ has polar rank two or
four, and $q+G$ has rank at least six minus that rank,
so $W(G)+W(q+G)\le48$. This excludes ten cells.

All five exterior sizes are now excluded at fifteen
singletons. Since the singleton count is odd, it is at most
thirteen in this branch.
