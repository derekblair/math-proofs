# Five-level affine ladder and the metabelian order-five marking

**Theorem.** Let F be an abelian group with no nonzero 2-torsion and let T be any additive automorphism. On two shores with levels 0,1,2,3,4 and fiber F, take these left-to-right edges whenever both levels exist:
```
color 0: (r,b) -> (r,b)
color 1: (r,b) -> (r+1,b)
color 2: (r,b) -> (r−1, T(b)+v_r), for arbitrary v_1,v_2,v_3,v_4 in F.
```
There is a simple cycle of length 4, 8, 16 or 32. For finite abelian F without the no-2-torsion restriction, the same graph has a simple power-of-two cycle of length at most 32·|F_2|. In particular this settles the order-five marked quotient Z²/⟨(5,0),(1,1)⟩ in finite metabelian bipartite dipole Schreier graphs. No assumption on order, kernel, invertibility of T−I or magnitudes of images of T^i−I is made. This is a written transfer with an exact finite branching certificate, not an end-to-end Lean proof.

## 1. Five levels in the target Schreier graph

Let A=[G,G], K=A∩H, and F=A/K. For each left/right quotient level r=0,…,4, parametrize the fiber by Hb x^r with b∈F. The five levels are distinct in G/(HA), and x has marked step +1, y step −1. Color-zero edges preserve b. For x-edges retained in the five-level strip, r=0,…,3, the representative x^r x=x^(r+1) shows that b is preserved. For y-edges retained in the strip, r=1,…,4, put z_r=x^r y x^(−(r−1)). Its abelianization is the marked vector (1,1), independent of r, so there is a common h∈H with that abelianization and we have z_r=h a_r with a_r∈A. Then
```
H b x^r y = H (h⁻¹ b h) a_r x^(r−1).
```
Conjugation by h⁻¹ preserves K, hence gives the common additive automorphism T of F. The a_r classes are arbitrary offsets from the certificate's perspective. Reverse edges use the inverse maps. The two omitted oriented edges per outside seam are not used. In particular a second wrap operator coming from (5,0), and the affine shifts across the seam, play **no role at all**.

This selects a subgraph inside the original graph. No comparison mod 5 is used for literal walks in the proof: both shores use the five actual levels 0,…,4 and a tape can never traverse a cross-seam edge. The quotient on 10 vertices itself has colors 1 and 2 forming a 10-cycle (start left, alternate forward color 1 and backward color 2, and each step adds 1 modulo 5). Color 0 connects opposite positions five steps apart, so it is the bipartite ten-vertex Möbius ladder, not the nonbipartite pentagonal prism.

The same local result applies whenever five consecutive levels are distinct in the finite-period slope −1 chart; in particular it improves the required marked period from the earlier N>7 corridor to N≥5. It also applies to slope 2 with the affine map on that matching: subtract 1 from the right-side levels to make the increasing identity matching the zero matching, then reverse levels to make the former zero matching the increasing one and the old slope-2 affine matching decreasing. These observations do not address shorter periods or unrelated slopes.

## 2. Exact affine offsets and local literal tapes

A prefix reached from fiber b has state T^s b + c, where s is its signed number of color-2 traversals (positive left to right). Each occurrence at decreasing color-2 edge r contributes its v_r to the offset, with the corresponding signed suffix power of T. More explicitly if E is the exponent at a later prefix:
- forward edge color 2 inserts +v_r immediately after the step, at current total exponent e; its later contribution is T^(E−e)v_r;
- reverse color 2 inserts −T⁻¹v_r immediately after the step, so its later contribution is −T^(E−e−1)v_r if e denotes the exponent after the step.

This is how the independent verifier reconstructs the offsets. In particular it does not use the search walk's prefix recursion. Its Laurent rows use variables indexed by r=1,…,4 and signed exponents, interpreted in the actual abelian group by sending (r,j) to T^j v_r. Identity edge colors cause no exponent or offset change.

Maintain a lattice of rows already known to evaluate to zero. For each literal node, the tape has dyadic length and its colored path stays strictly on the five displayed levels, returning to the initial level and shore. It starts at b=0, so closure holds whenever its Laurent offset belongs to the lattice, with **no need for its net exponent to vanish**. A repeated vertex on the same shore and at the same level would make one of the listed prefix offset differences vanish, irrespective of the exponent on those prefixes, because the starting fiber coordinate is zero. The independent verifier enumerates every such pair. Distinct shores or levels cannot collide. If there is a collision, the corresponding child adds the residual row (the difference after subtracting known-zero rows) and its shifts by 0, ±1, ±2. These additions all evaluate to zero because T is additive and invertible.

All lattices are represented by exact integer column Hermite bases. Saturation at 2 is allowed: a row with twice its value known zero already has value zero, because F has no 2-torsion. The code chooses a parity dependence of the integral basis, checks that its resultant row has even coefficients, and appends half that row. It recomputes the exact HNF after each step. Each branch strictly enlarges its known lattice, and the supplied proof checks every reachable node, not termination of an unbounded search.

## 3. Fixed-point terminals by Laurent augmentation

The key additional terminal is not a zero-origin literal tape. Its outer path is a **simple** C4 or C8 on the five-level base, with net linear part T^s for s=+1 or −1. Let its return be T^s b+c. Let aug denote the integer Laurent augmentation that replaces every T^j v_r by the formal variable v_r, or equivalently forgets exponents and adds coefficients per lamp. The test is
```
aug(c) in the integer span of the augmented known relations.
```
This is not an assumption that T=I. To justify it, subtract a combination of the known rows with the same augmentation. For each integer j and each v, T^j v−v lies in the image of T−I: telescope powers for j≥0, and for j=−k use
```
T^(−k)v−v = −(T−I) · sum_(i=1..k) T^(−i) v.
```
Thus evaluating the remaining augmentation-zero row yields c=(T−I)w for some element w of F; the actual relations evaluate to zero. Equivalently evaluation in F/(T−I)F factors through aug. There is an exact fixed point with the correct signs: if s=1 start at b=−w; if s=−1 start at b=T w. In each case T^s b+c=b. Because its base path is simple, that closed lift is simple from the chosen point. This terminal neither divides by T−I nor needs its image to be all of F.

The independent verifier recomputes this augmented lattice and explicitly requires a simple base cycle, no wrap, and final exponent ±1 for each terminal. The 3,930-node archive consists of 3,136 fixed-point terminals and literal tapes of lengths 8,16,32 (156, 464, 174 respectively). Under a hypothetical absence of dyadic cycles, every literal node would lead via an actual collision to a tested strict child. Since every terminal already constructs a cycle, this is impossible. There are no unchecked cases.

## 4. Finite even fibers

Let F_2 be the characteristic 2-primary subgroup of finite abelian F. All affine matching maps descend to F/F_2, which has no nonzero 2-torsion. Above a simple cycle of this quotient, the first-return map on its start F_2-coset is affine on a finite abelian 2-group. Write the permutation order as 2^a u, u odd. The average of the u orbit values of its 2^a-th power is defined since multiplication by u is invertible on that group. Affine maps preserve this average, so it is fixed by the 2^a-th power. Its exact first-return period is a power of two at most |F_2|. Take that many laps: different positions within a lap have distinct quotient vertices; equal positions in different laps cannot coincide by bijectivity of each prefix transport and exact period. This lifts a simple dyadic cycle with length at most 32·|F_2|. The proof applies to the open ladder, so it never introduces a cross-seam comparison.

## Replay

Run `python3 verify.py` with Python 3 and SymPy 1.14.0. The source reconstructs exact signed suffix powers and each coordinate step (every intermediate level must be in 0,…,4), uses integer HNF, verifies the parity saturations and every branch, and does not use a generator's output other than the literal tape certificate. This covers the stated affine ladder and index-five case, not the whole unrestricted Erdős–Gyárfás problem.
