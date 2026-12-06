# Rank-seven translation stabilizers are unreachable at six marks

Let E be the even subset space of six marks, dimension five over F₂.
Write normalized rooted fluxes as (p,v)∈E×E with the fixed stem
palette as in the [five-mark algebra](../prescribed-cdc-five-symbolic/README.md).
Every rooted profile X is τ-invariant for τ(p,v)=(p,v+p).
Let H={h:X+h=X} be its translation stabilizer. For a nonzero
weight-two u∈E, call span{(u,0),(0,u)} the pure pair K_u.
Consider a nonempty half profile without a full vertical fiber
or horizontal row (thin) and with no K_u contained in H.

**Conclusion.** A reachable such profile has dim H≤6, so its
translation stabilizer has at most 64 elements. More generally,
any reachable affine-coset profile with no pure pair has cardinal
at most 32 at six marks, or at most eight at five marks.
These are pruning rules, not a six-mark flow result.

## τ alone and the maximal algebraic frontier

Let P be the image of H in the p-coordinate, U its vertical kernel
{v:(0,v)∈H}, and W its horizontal kernel {p:(p,0)∈H}.
Since τh+h=(0,p) for h=(p,v)∈H, we have P⊆U.
Also W cannot contain a weight-two vector: (p,0)∈H would
give (0,p)∈H by τ.

Any dimension-three subspace of E contains weight two. Otherwise
its seven nonzero vectors each have weight ≥4, contributing at
least 28 ones overall. Each of the six coordinate evaluations is
a linear functional with at most four ones, contributing at most
24. Thus dim W≤2. Projection onto v gives dim H≤7.
The analogous argument in five marks with a dimension-two
subspace gives at least 12 ones versus at most 10, so dim W≤1.

If dim H=7, then dim P+dim U=7 and P⊆U. The possibilities
are (2,5),(3,4); (2,5) gives a full vertical fiber in any nonempty
H-invariant profile. In (3,4), let U=ker φ; then

    H = {(p,v): p∈P, φ(v)=ℓ(p)}

for a linear functional ℓ on P. Since W=ker ℓ has dimension at
most two, ℓ is nonzero and W has dimension exactly two.
Its three nonzero vectors all have weight four: the weight-six
vector plus any weight-four vector would have weight two.
The three complements of the weight-four supports are then a
perfect matching of the six marks. Conversely each such matching
gives one W, for 15 possibilities.

There are two H-cosets over any particular p-coset of P; their
union contains a full vertical fiber. Even a single H-coset
above a p-coset with φ(p)=1 is invalid: τ exchanges the two
cosets, so an invariant profile there would have to take both.
There are precisely two p-cosets with φ(p)=0; hence a thin
τ-invariant profile with this H can have at most two H-cosets.
Two distinct H-cosets in a binary group form one coset of a
larger subgroup, so their stabilizer would have dimension ≥8
and contain some K_u. Therefore at rank seven the whole profile
would be a SINGLE affine H-coset of size 128.

For a finite cross-check, projection onto v is onto when
dim H=7 and dim W=2. Thus also express H as p+W=F(v).
τ means F(p)=0 for any H member. Therefore W⊆ker F,
F factors as an endomorphism of E/W, and its square is zero.
This three-dimensional quotient map has rank at most one.
Rank zero is the rich (2,5) case; rank one gives 21 maps:
choose any nonzero image u (seven ways) and a nonzero linear
functional killing u (three ways). There are four τ-stable
H-cosets for each W and map. classify.py enumerates all
1,260 algebraic candidate shapes and nine S₆ orbits
(orbit sizes 45 twice, 90 five times, 360 twice). These are
not claimed reachable. SquareZero.lean independently checks
the exact quotient-map count and rank bound by ordinary decide.

## A general reachable-affine-profile obstruction

Let σ_B and σ_C denote the palette involutions fixing B and C
in the balanced translation coordinates. They may be taken as
(p,v)↦(p+v,v) and (p,v)↦(v,p) respectively. For EVERY
τ-invariant subgroup H as above,

    H ∩ σ_B H = H ∩ σ_C H = W × W.

Indeed H is given by p∈P and v+U=F(p) for a linear map
F:P→E/U with kernel W. For both (p,v) and (p+v,v) to be
in H, we must have v∈P⊆U, so F(p)=F(p+v)=0 and
p,v∈W. In the swap case p,v both lie in P⊆U, forcing
the same kernel equations. The reverse inclusions are immediate.

Suppose an actual rooted branch has entire profile equal to one
affine H-coset. A leaf has one point. Otherwise use the two
nonempty child profiles and consider the first oriented fork sum,
after the palette changes that give the stems B and C. Keeping
one point in the opposite child fixed shows that every difference
in a recolored child belongs to H. The span of those differences
also belongs to H, and is invariant under σ_B or σ_C respectively
because the child is invariant under its own fixed-stem swap.
Affine normalization can shift the points but does not affect
differences. Thus both recolored child difference spans lie in
W×W. The first oriented sum fits into a single W×W-coset; the
second is its τ image. Their union has at most 2·|W|² points.
This proves the claimed ≤32 at six and ≤8 at five. In particular
none of the nine rank-seven algebraic orbit types is reachable.

The method does not exclude nonaffine, rank-six stabilizers.
It doesn't conclude anything from a large affine *hull* unless
the entire profile actually equals a coset, and it does not
assume full palette invariance of a fixed-stem profile.
The initial τ-only maximal-rank idea also arose during an
interactive mathematical peer critique; the proof and enumeration
here were checked independently.

## Exact affine hull from the two child supports, at any number of marks

The intersection lemma applies to L=span(X−X), the affine difference
span of any rooted profile, as well as to a translation stabilizer.
It is τ-invariant. Let W be its horizontal kernel. At a fork the
same argument puts both recolored child spans into W×W. Differences
within either orientation are in W×W; for a first-orientation point
z=(p₀,v₀), the cross-orientation difference τz−z=(0,p₀).
Conversely W×W⊆L by τ. Thus exactly

    L = W × V,    V = W + span{p₀}.

In particular the horizontal projection really is W. For the two
child hulls W_i×V_i, the first-coordinate projection of the first
oriented sum's span is V_1+V_2 by the maps (p,v)↦(v,p)
and (p,v)↦(p+v,v), using W_i⊆V_i. Differences between
orientations have first coordinate zero at matching points, so
this is also the entire parent W.

For a set S of labels let E_S be its supported even vectors.
Induction now gives V_i=E_{S_i}, and the root base v-coordinate,
modulo its W, is e_j+t for some label j in its support.
This holds at a leaf. At a fork, the two child base p-coordinates
belong to their V_i (by τ) and hence to the new W, so the parent's
v-coordinate p_left+v_right is congruent modulo W to the right
child's representative e_j+t. Its p-coordinate v_left+p_right+
v_right is congruent to e_i+e_j for some i from the left support
and j from the right. Therefore W=E_{S_1}+E_{S_2}. If the supports
meet, this is already the whole E_{S_1∪S_2}, as all even
pair differences can use the common label. If the supports are
disjoint, e_i+e_j is outside W and adjoining it gives all of
E_{S_1∪S_2}. The parent's V is thus exactly E_{S_1∪S_2}
in either case. When supports are disjoint, the first affine
coordinate lies outside W, not merely in some coset of it.

This sharpens the affine-coset bound earlier: W is spanned by
weight-two vectors. If X itself is an affine coset, its stabilizer
equals L and every such horizontal vector provides a pure pair.
Hence an actual reachable affine-coset profile without a pure pair
has W=0 and size at most TWO, for any number of marks. For a
nonaffine profile, a weight-two vector in its affine span does
NOT imply translation invariance. hulls.py independently checks
the exact span, support and base-class identities on each internal
node of 750 literal random rooted examples, with 2–6 available marks.

## Rank six needs overlap and full support

If the two child supports S,T are disjoint, the two oriented
components are disjoint even before considering affine spans:
their actual total load on S is B or C. A parent stabilizer acts
on these two orientations, since restriction of a fixed translation
adds the same aggregate load on S everywhere. Its kernel H₀
preserves both, and has codimension at most one in H.
Each orientation is a Cartesian product of the child profile
sets, expressed in actual disjoint mark coordinates. Therefore
a member of H₀, restricted to S, stabilizes that child's profile
in BOTH palette frames. The same holds over T. Conjugating the
intersection lemma gives the W_child² bound in each support.
Hence

    dim H ≤ 1 + 2(dim W_S + dim W_T),

with W_i now the horizontal kernel of the CHILD'S translation
stabilizer, not of its affine span. A parent with no pure pair
cannot have one in a child: full palette-invariant pair
translation stability propagates through both orientations.
With at most six available labels and disjoint nonempty supports,
one of the sizes can be 4 or 5 but not both; its W rank is at
most one by the same counting argument, and supports of at most
three have W rank zero. Thus dim H≤3 across disjoint supports.

Finally suppose a thin no-pure-pair profile has stabilizer rank
six. Its support cannot have at most five labels: projection to
v on its supported difference space has dimension at most four,
so the horizontal kernel would have dimension at least two, which
already forces a pure pair there. Its children must overlap by
the preceding result. The other possible kernel/projection ranks
are (dim P,dim U)=(1,5), (2,4) and (3,3). The first is rich.
In the second, if a point has p∉U then τ pairs the two cosets of
U in that vertical fiber; H-invariance fills both and therefore
makes the profile rich. Thus every p lies in U, which contradicts
the exact full-rank horizontal affine span for overlapping child
supports covering six labels. Only the rank-(3,3), P=U,
overlapping six-support case survives these reductions.

For this surviving rank-six type, the full affine hull E×E
requires at least five H-cosets, since their images affine-span
the four-dimensional quotient. Over any fixed projected
p-coset a in E/U, there are four H-cosets and τ translates them
by the associated a. At a=0 the profile can use at most three;
at each of the three nonzero a it can use at most one of two
2-cycles in this action, or use none, to avoid a full fiber.
Thus it uses at most nine cosets. Its possible sizes are only
320, 384, 448, 512, 576. For any one candidate subgroup, at most
15·3³=405 selections survive these vertical-fiber and τ tests
before enforcing the full affine span, actual stabilizer,
horizontal thinness, and reachability.
