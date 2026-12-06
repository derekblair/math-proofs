# Erdős sparse halves on C₈ × F₂ʳ, every rank

**Theorem.** For every r≥0, every triangle-free Cayley graph on
C₈×F₂ʳ has a half spanning fewer than N²/50 edges.
This is a written proof using the [Cai–Chen–Zhang 7/50 spectral preprint](https://arxiv.org/abs/2610.14503)
and published binary sumset results. It is not formalized in Lean,
independently reviewed, or a solution to unrestricted Erdős #128.
Initial searches found no matching complete theorem; no priority
claim is made.

For an empty graph this is immediate. Let λ be the least normalized
adjacency eigenvalue. If a least character has order at most four,
its real-plus-imaginary part is a balanced sign eigenvector, so the
exact minimum for a half is N²(α+λ)/8 as in
[NORMAL-TWO-GROUPS.md](NORMAL-TWO-GROUPS.md). The spectral theorem
then gives the result (even the earlier 15/94 bound suffices here).

Otherwise choose a least character of order eight and its quotient
π:G→C₈. Its kernel K is elementary abelian: any element of K has
first coordinate 0 or 4 in the original C₈×F₂ʳ factorization,
since the original order-eight generator has odd image and every
image from the binary factor is 0 or 4. A lift of 1 splits this
quotient. Use the coordinates and normalized masses a,b,c,d,e from
[ORDER-EIGHT-QUOTIENT.md](ORDER-EIGHT-QUOTIENT.md). If the two original
whole-fiber halves fail, the reduction gives

    3/8 < d ≤ 1/2,      d−b > g = (4/25)(1+√2),      b < 29/250.

The case a=0 is already covered by the
[sumset-period repair](ORDER-EIGHT-INDEX-FOUR.md).
In the remainder a>0. Let T⊆K correspond to S₃.

## When T does not affinely span K

It lies in one affine hyperplane coset. Since d>3/8>1/4,
it occupies more than half that coset, so T+T is the whole
hyperplane. In exponent two T−T=T+T. The stabilizer of
S₃−S₃ is therefore exactly that index-two hyperplane.
The [difference-period repair](ORDER-EIGHT-DIFFERENCE.md)
uses only this period and a>0 and supplies a sparse half.

## When T affinely spans K

[Even-Zohar, Lemma 18](https://arxiv.org/pdf/1108.4902#page=10)
gives |T+T|≥7|K|/8 for an affinely spanning set with density
3/8<d≤1/2. Indeed F̃=1/d lies in [2,8/3), so t=3 and s=0 or 1
in that lemma, and the coefficient after dividing by F̃ is 7/8.
The binary equality T+T=T−T and the absence of triangles show
that (after subtracting first coordinates) both S₀ and S₂ are
disjoint from T+T. Thus a,c≤1/8.

Failure of the consecutive cut now yields
4(a+c)+6b+2d>64/25, hence b>7/75. In particular
d>b+g>479/1000. It also implies
a+c>39/100−3b/2>216/1000, so both a,c>91/1000.
Consequently |T+T|<(1−91/1000)|K|.

Let H stabilize T+T. [Kneser](https://arxiv.org/abs/1303.3539)
gives |H|≥(2d+a−1)|K|>|K|/32. The possible indices are 1,2,4,8,16.
Index 16 would require T to occupy at least eight H-cosets,
giving at least 15 sumset cosets and leaving a≤1/16.
Indices 1,2,4 are impossible: the full-span image of T in a
binary quotient of order at most four adds to the entire quotient,
contradicting a>0. At index eight the full Kneser bound and the
nonempty complement give exactly four T cosets and seven sumset
cosets. The quotient of T is an affine tetrahedron U in F₂³.

If h denotes the sum of the four vertices of U, then h≠0
and h is the unique missing point of U+U. Thus S₀,S₂,S₆
are supported only on h in the secondary quotient. Every T slice
in U has mass at least d−3/8>104/1000, which together with
c>91/1000 exceeds 1/8, the capacity of a secondary slice.
Therefore S₃+S₆ fills all secondary slices indexed by U+h
in fiber 1. The complement of U+h is U, since the tetrahedron
does not contain a pair summing to h. So S₁,S₇ are supported
in U as well. Finally S₂+S₂ fills secondary slice 0 of fiber 4,
since 2c>1/8; hence S₄ has no secondary-coordinate-0 mass.
A translate by any generator in S₀ gives e≤1/2.

## Average four binary cuts on C₈ × F₂³

For each vertex v of U, let ℓ_v(u)+ε_v be the unique affine
binary form that is 0 at v and 1 at the other three vertices of U.
Its linear part satisfies ℓ_v(h)=1, by summing the four values.
The four linear parts are distinct, so they are exactly the four
linear forms taking value 1 at h. Use the balanced sign
(−1)^(ℓ_v(u)+ε_v j) on (j,u)∈C₈×F₂³. Each of the four cuts
separates all generators in S₀,S₂,S₆. At any fixed point of U
in an odd fiber, exactly one cut fails to separate the generator.
At an even fiber the linear parts are used without the twist.
A point other than 0 or h has linear value 0 in exactly two of
the four forms; h has value 1 in all. Since S₄ has no point
at 0, at most half of that fiber's total mass fails on average.

For a sign character, a generator with sign +1 contributes
|K| times its fiber mass to the within-half degree, and the
half has N/2 vertices. Therefore its edges are at most N²/32
times the mass of the generators not separated, in units of |K|.
Averaging the four cuts gives mass at most

    (b+d+e)/2 < (29/250+1/2+1/2)/2 < 16/25.

One of the cuts has fewer than N²/50 edges. This exhausts both
affine-span cases, in every rank.

The replay checks all 56 affine tetrahedra, all 224 cut signs,
and the exact averaged edge identity on 152 actual symmetric
sum-free Cayley graphs following the tetrahedral support.
Run `node check-order-eight-binary-kernel.mjs`.

The next family is abelian exponent eight with more than one
nonbinary factor. The key binary sumset and tetrahedron steps
do not automatically extend to kernels with elements of order
four or eight.
