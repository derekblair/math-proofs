# The marked order-six C2×C3 quotient

The marked quotient is C2 × C3, with color 1 advancing the lane and
color 2 advancing the layer; color 0 is identity. Consider a proper
metabelian Schreier-dipole cover of this outer graph. Each fiber is
a copy of the abelian group F=A/(A∩H), where A=G'. In chosen coset
representatives its edge maps are affine. The linear part of an
outer-closed walk of integral winding zero is identity: its word
lies in A and acts on the fiber by translation.

Omit the wrap from layer 2 to 0. Choose coordinates so all color 0
edges, and all remaining color 2 edges, act as identity. This is
possible by propagation along the two disjoint lane trees, each
consisting of three color 0 and two color 2 edges. For layer j let
A_j be the color 1 map from left lane 0 to right lane 1 and B_j the
inverse of the color 1 map from left lane 1 to right lane 0. Both
are viewed as maps from lane 0 to lane 1. All A_j have the same
linear part, as do all B_j: the relative closed loop comparing
two same-named maps has winding zero. Make A_0 identity by a
single coordinate change in lane 1. Each A_j is then a
translation and the B_j have one common linear part L.

**Proposition.** The graph has C4 or C16 if L=I. More generally,
this holds if the translation parameters of both A_j⁻¹ A_(j+1)
and B_j⁻¹ B_(j+1) are fixed by L for j=0,1. In particular the
graph has C4 or C16 if F has prime order. The proof below removes the restrictions of this preliminary proposition.

### Local argument

From left lane 0 to left lane 1 at layer j there are two length-2
arms, colors 10 and 01, which realize A_j and B_j. To these one
can add either length-4 arm 2012 or 2102 to get a projected
internally disjoint theta. They realize A_(j+1) and B_(j+1)
respectively. The two long arms need not be disjoint from each
other: use two separate thetas.

Any such weighted theta with pairwise commuting arm gains
identity, G and T has a simple C16 if v, G(v), T(v) are pairwise
distinct at even one fiber point v. Run the six arms with gains
identity, G, T, identity, G, T, alternately forward and backward.
The successive left states are v, G⁻¹v, TG⁻¹v; the right states
are v, TG⁻¹v, Tv. Commutativity gives closure. The three left
and three right states are distinct by hypothesis, and all
inner vertices are distinct: different arm types have disjoint
projected interiors and each repeated arm is injective at any
fixed interior position. If two *short* gains agree at any
point, their lifted pair is a simple C4.

Choose a layer and first normalize its A_j to identity by an
affine chart change in lane 1 across both layers. Put
G=A_j⁻¹ B_j and T=A_j⁻¹ A_(j+1). Then G has linear part L and
T is a translation, so they commute when its gap is fixed
by L. If T is nontrivial then T(v)≠v for every v. The absence
of C4 and C16 forces G(v)=T(v) for every v, so L=I.
The identical argument with A and B exchanged uses
G=B_j⁻¹ A_j and T=B_j⁻¹ B_(j+1). Its linear part is L⁻¹,
and the stated invariance condition entails commutation.
Consequently, if L≠I and the commuting-gap hypothesis holds,
A_j=id and B_j=B across all three layers, where B has no fixed
point (else C4).

### Literal closing cycle

If L=I, all gains are translations. Absence of C4 gives two
distinct short gains in every layer. In each local theta,
absence of C16 confines the long gain to one of the two
short gains. Therefore the unordered pair is identical
across all three layers. Write it as {0,d}, where d≠0 because
A_0=id and C4 is absent. Set A_j=b_j d and B_j=(1−b_j)d
with b_0=0 and b_1,b_2 in {0,1}. The following literal
C16 recipes use no omitted wrap edges:

| (b_1,b_2) | colors |
| --- | --- |
| (0,0) | 0101012010201212 |
| (0,1) | 0101012010210212 |
| (1,0) | 0101012101201202 |
| (1,1) | 0101012101210202 |

From left lane 0 at layer 0, the integer coefficient of d
returns to zero along each tape; each pair of visits to the
same projected site differs in coefficient by exactly one.
These literal integer checks are replayed by verify.py.

If L≠I but the gaps vanish, use the first tape with the same
integer coefficient bookkeeping to track B^e applied to the
starting point. The gain maps are all identity, B or B⁻¹ and
the same integer checks apply. Since B has no fixed point,
states whose exponents differ by one are distinct.

For prime order F, L is multiplication by a field scalar.
If L≠I, any A_j⁻¹ B_j has a fixed point, yielding C4. If
L=I use the translation proof. The same argument applies to
a one-dimensional field-linear model, without presuming
general additive automorphisms of an extension field are
linear over that field.

Run `python3 -I verify.py` (standard library). This checks the
literal geometry and independent exact finite graph controls,
not the general affine theorem in Lean.

### Generic noncentral gap, a further conditional result

It is enough to consider a single adjacent slab after normalizing
its first A to identity. Write the four arm maps as id, G in the
first layer and T_t, K in the second, where G(v)=Lv+a,
K(v)=Lv+b and T_t(v)=v+t. If t≠0, Lt≠t, Lt≠−t and
|im(L−I)|≥8 then the graph has C4 or C32. The same geometry applies after reversing the two lane labels and renormalizing the first short gain, as made explicit below.

The tape 01012012101021020121021010201201, from left lane 0
of the first layer, closes identically as an affine map.
For each potential same-site collision, its coordinate
difference, up to multiplication by ±L^k, belongs to the
following set, with Δ=G(v)−v for starting point v:

    t, t−Lt, t+Lt,
    t−Lt+L²t−LΔ, t−Lt+Δ, t−Lt−LΔ, t+L²t−LΔ,
    t+Δ, t−LΔ, Lt−Δ, Δ.

The exact tape/coordinate check is in verify_affine32.py.
The first three differences are nonzero by hypothesis.
The last difference is also nonzero if no C4. Each of
the other seven differences vanishes for at most one Δ
since its linear coefficient in Δ is ±I or ±L. But Δ
ranges over an entire coset of im(L−I), of size at least
eight. Thus there is a genuine starting fiber point
separating all same-site pairs. This proves the stated C32
without a generic-position assumption about individual vertices.

## Full exclusion, without a restriction on the abelian fiber

**Theorem.** In the marked order-six case above, a simple power-of-two
cycle of length at most 64 exists. In fact the three-layer strip with
one set of wrap edges removed already contains it. The proof works
also for an infinite abelian fiber. This is one marked quotient case,
not the other residual marked quotients, a Lean theorem, or a general
Erdos–Gyarfás result.

### Remaining tape tests

In either normalized adjacent slab as above, suppose t≠0 and Lt=−t.
The tape 1020121021010102 closes identically. Its possible same-site
collisions, up to an invertible signed Laurent shift, have differences
t, Γ, Γ−t, where Γ=K(v)−v. The symbolic check in verify_affine32.py
uses only Lt=−t. Γ=t is impossible if no C4 in the second layer;
t≠0 by hypothesis. If Lt≠t then L≠I, so K cannot fix every v, and a
point with Γ≠0 gives C16. If Lt=t, use the commuting-gap theta
argument instead. Thus a nonzero gap with Lt=t or Lt=−t already
forces C4 or C16.

Put J=im(L−I). Work under the assumption of no C4. The displacement
Δ runs over one coset of J. This coset is nonzero in F/J: otherwise
some v has Δ=0, giving C4. There is an analogous statement for
both orientations in every layer. Because L acts as identity on
F/J, the seven nontrivial roots of the C32 collision differences
from the preceding section, listed as values of Δ, are

    L⁻¹t−t+Lt, Lt−t, L⁻¹t−t, L⁻¹t+Lt, −t, L⁻¹t, Lt.

If Lt differs from both t and −t, the three pure t-clashes cannot
occur. The residue classes of the seven roots, in their displayed
order, are

    t, 0, 0, 2t, −t, t, t  (mod J).

If t∈J then all are excluded. Otherwise any nonzero coset has at
most four of them: three come from t, and collision with −t adds
at most one; 2t cannot equal t for nonzero t. Therefore |J|≥5
implies a C32 whenever there is a nonzero non-eigenvalue gap.
If there is no such gap, the earlier theta and anti-gap arguments
rule out all nonzero gaps. In that situation all A_j=id and all
B_j=B, and the literal C16 from the earlier section applies.

### Small images

If |J|=1 all maps are translations, already handled. For |J|=2
or 4, project the whole three-layer strip modulo J. The quotient
maps are translations and the strip remains a proper cover of
its distinct projected colors. A quotient simple C4 or C16
lifts to a simple dyadic cycle: a once-around lifted tour
permutes the two or four points of the fiber over a chosen
cycle vertex, and every permutation on two or four points
has an orbit of length 1, 2 or 4. A simple projected cycle
repeated along one orbit has no lifted collisions before its
first return. The length is at most 64. This argument is only
for the particular fiber cardinalities two and four, not an
assertion about arbitrary finite 2-power permutations.

The previous argument for |J|≥5 includes |J|=6 and |J|=7,
so it remains to treat precisely |J|=3. In this case J is cyclic
and L preserves J, acting on it either by +1 or by −1. For a
gap with Lt≠±t, write r=(L−I)t, a nonzero element of J. If
L|J=−1 then L²t=t and L⁻¹t=Lt=t+r. If t has order 2 modulo J,
then 2t∈J. Since L−I acts as −2=1 on J we have 2r=2t,
so 2t=−r, and this would imply Lt=−t, excluded. When t has
order other than 2 modulo J (and t∉J), the nonzero root coset
t has at most two distinct roots: t+2r and t+r; the cosets
2t and −t may merge but then have at most two. Thus the
C32 tape succeeds for some Δ. Hence this sign case is solved.

Suppose L|J=+1, so N=L−I satisfies N²=0 and im(N)=J. If a
nonzero noneigen gap does not already give C32, the residue
list forces Δ≡t mod J. Indeed t has neither order 1 nor order
2 modulo J: the former puts t∈J and then Nt=0, and the latter
implies 2r=N(2t)=0, likewise impossible. All nonzero cosets
other than t thus contain at most two roots. This conclusion also holds after literally interchanging the lane
labels. That swap preserves the three-layer bridge layout and replaces
the two short arm maps by A'_j=B_j⁻¹ and B'_j=A_j⁻¹. Renormalizing
A'_j to identity by composing the destination coordinate with B_j
gives comparison map B_j A_j⁻¹ (linear L) and next first short map
B_j B_(j+1)⁻¹ (a translation). Thus the same tape applies with the
same invariant subgroup J.

In the unnormalized strip, write a_j for the translation
parameter of A_j and b_j for the additive constant of B_j.
Use overbars for reduction in F/J. The no-C4 condition entails
d_j=bar(b_j−a_j)≠0. Write u=bar(a_(j+1)−a_j) and
w=bar(b_(j+1)−b_j). In the first normalized orientation a
nonzero gap forces u=d_j. In the actual lane-swapped orientation above the displacement
of B_j A_j⁻¹ is d_j modulo J, and the translated gap of
B_j B_(j+1)⁻¹ is −w. If that gap is nonzero before projecting,
the same no-cycle argument then forces −w=d_j. These conclusions follow
from the preceding paragraph unless a cycle has already been
found. A gap fixed by L and nonzero was ruled out earlier.
Thus if exactly one gap is zero, d_(j+1)=d_j+w−u=0, giving
C4, a contradiction. If both are zero the ordered pair stays
literally unchanged. If both nonzero, then u=d_j and w=−d_j,
so the pair is swapped modulo J. Invariant unordered short
pairs across all three layers now follow.

If there are no swaps in either adjacent slab, all original
A_j=id and B_j=B, since every nonzero gap is either an
actual swap or already yields a cycle. Use the literal C16.
Otherwise in F/J the unordered pair is {0,d}, d≠0, and the
first short gain at j is bit b_j times d, with b_0=0.
The following further literal tapes close in the quotient
and have projected equal-site coefficients differing by 1:

| (b_1,b_2) | colors | total linear exponent q |
| --- | --- | --- |
| (0,1) | 0101012010210212 | 1 |
| (1,0) | 0101012101201202 | 2 |
| (1,1) | 0101202101010212 | 2 |

The exact exponent counts one L for each forward B-map and
one L⁻¹ for each backward B-map. These counts and projected
collision checks are independently replayed in verify_final.py.
The actual once-around gain is v↦L^q v+c with c∈J, since the
quotient translation is zero. Now L^q−I=qN, surjective onto J
because q=1 or 2 and |J|=3. Choose v solving qN(v)=−c.
The tape then closes, and simplicity follows by projection
to the already simple quotient tape. This finishes all cases.

## Replay of the full result

    python3 -I verify.py | diff - CONTROL.log
    python3 -I verify_affine32.py | diff - AFFINE32.log
    python3 -I verify_final.py | diff - FINAL.log

The scripts use only the Python standard library. They
verify literal geometry, Laurent tape closure and clash
lists, and independent finite affine graph controls.
The orbit, coset and case analysis above is a written
mathematical proof. There is no end-to-end Lean claim,
and no literature priority claim.
