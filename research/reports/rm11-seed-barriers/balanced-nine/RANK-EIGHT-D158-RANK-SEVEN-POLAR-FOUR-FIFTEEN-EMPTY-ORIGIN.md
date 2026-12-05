# Three-zero rigidity also excludes fifteen singletons with an empty origin

In the seven-dimensional, restricted-polar-rank-four
branch of the 33-site, minimum-cut-twelve, weight-136,
rank-eight, half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
fifteen singletons cannot have an empty origin. This is
an analytic argument, not checked in Lean, and does not
exclude the other origin multiplicities.

For $s=15,n_0=0$, the moment identity forces restricted
quadratic weight 48 and a budget of exactly three centered
zeros. Use the [three-zero lemma](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-THREE-ZERO-RIGIDITY.md)
on the centered vector
[
T=1_S+2,1_D-2\delta_t,qquad |S|=16,quad |D|=9,
quad t\in S,quad D\cap S=\varnothing .
]
As in that lemma, the exterior squared-energy congruence
makes the effective size on the plane even, and radix
inversion then makes all sheet masses even. Thus the
masses are one zero, one eight and six fours, every
sheet has unit-site XOR zero, and every sheet transform
is divisible by four. The six digit-one frequencies
each have exactly one nonzero sheet of magnitude four.
There are no centered zeros on nonzero digit-zero
tangent fibres.

An ordinary mass-four sheet is either a singleton
two-plane or two doubletons. The latter is active on
its tangent hyperplane, which contains at least two
digit-one frequencies. There can be at most three
such sheets. A nonzero tangent value of magnitude
eight uses the entire digit-zero energy, so all other
sheets must vanish there.

We will also use the following observation. Suppose three
ordinary doubleton-pair sheets consume the six digit-one
frequencies. Write their hyperplanes as $\ell_i=0$.
They each meet the six sites in exactly two points.
If $a_i$ is the polar-dual vector of $\ell_i$, the
nondegenerate quadratic Walsh sum shows $q(a_i)=0$,
since
$W(q+\ell_i)=(-1)^{q(a_i)}W(q)$ and the hyperplane
intersection size is two. Translation by $a_i$ then
interchanges the two sites of the intersection.
The XOR of all six digit-one sites is zero (every
linear cut there has even size). Thus $a_1+a_2+a_3=0$
and $\ell_1+\ell_2+\ell_3=0$. The three sheets cannot
all vanish at any tangent frequency.

The anchor $t$ cannot be in the zero-mass sheet: its
raw mass would be two, and its positive even number
of odd sites cannot be two distinct sites of XOR zero.

## Anchor in the mass-eight sheet

Its raw mass is ten. Its unit-site count is divisible
by four, since the other sheets contribute multiples
of four to $|S|=16$. It is either four or eight.
With eight, there are four ordinary doubleton-pair
sheets, impossible. With four, there are exactly three,
which consume the digit-one frequencies, so the
anchored mass-eight sheet vanishes on all six.

It has four unit magnitudes (one negative) and three
doubletons, so its total tangent squared transform is
$16(4+4\cdot3)=256$. At zero it contributes 64.
The nine nonzero digit-zero frequencies cannot supply
the remaining 192 with magnitudes at most four.
Hence some nonzero frequency has magnitude eight,
forcing the three ordinary doubleton-pair sheets all
to vanish there, contrary to the observation.

## Anchor in a mass-four sheet

Its raw mass is six. Its unit-site count is four or
six. If six, the mass-eight sheet must also have six
unit sites by reduction modulo four, leaving four
ordinary doubleton-pair sheets, impossible.
If the anchored sheet has four unit sites, the heavy
sheet has zero, four or eight. With eight there are
again four ordinary doubleton-pair sheets.

If the heavy sheet has four unit sites, there are
three ordinary doubleton-pair sheets. The heavy sheet
must vanish on all six digit-one sites. Its four unit
sites form a two-plane with direction $P$; its other
two sites are doubletons. The two Walsh contributions
each take values zero or $\pm4$. Their supports on
the six sites therefore coincide: the intersection
of $P^\perp$ with those sites equals the intersection
of the doubleton-pair hyperplane with those sites.
The latter has size two or four, and $P^\perp$ has only
three nonzero points; the size must be two.
Those two points span $P^\perp$, so the doubleton-pair
hyperplane contains $P^\perp$. The difference of its
two doubleton sites consequently lies in $P$. The
entire heavy support spans an affine space of dimension
at most three, and some nonzero tangent frequency
has magnitude eight. This again forces all three
ordinary doubleton-pair sheets to vanish, impossible.

It remains that the heavy sheet is four doubletons,
and there are two ordinary doubleton-pair sheets.
If the four heavy sites form an affine plane, its
two-dimensional annihilator has magnitude eight on
all its nonzero frequencies. It meets a doubleton-pair
hyperplane in a nonzero frequency, impossible.

Otherwise the four heavy sites have nonzero XOR.
On the affine linear cut of their XOR, an odd cut
of the four points gives heavy magnitude four.
At least two digit-one sites lie on this cut.
Together with the two ordinary doubleton-pair
sheets, this consumes all six, so the anchored
mass-four sheet must vanish on every digit-one site.

That last condition is impossible. Write its four
unit sites as the affine plane $t+P$, and its sole
doubleton as $d$, with $d\ne t$. The anchored
transform is
[
4\chi_t(y)1_{P^\perp}(y)+2(\chi_d(y)-\chi_t(y)).
]
It vanishes at a digit-one site exactly when
$1_{P^\perp}(y)=(d+t)\cdot y$ as binary digits.
Thus the intersection of the six sites with
$P^\perp$ equals their intersection with the affine
hyperplane $(d+t)\cdot y=1$. It has size two or four
by the quadratic character sum, and at most three
because $0\notin\{q=1\}$. Hence it has size two.
For its polar-dual vector $a$, the same Walsh sum
now gives $q(a)=1$. Translation by $a$ interchanges
the two sites, so $a$ is their difference. But inside
the linear two-plane $P^\perp$, the difference is
its third nonzero point, where $q=0$. Contradiction.

All anchor positions are excluded.
