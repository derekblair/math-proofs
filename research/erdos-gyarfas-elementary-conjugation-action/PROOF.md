# Regular metabelian covers with noncyclic elementary conjugation image

Let G be finite and metabelian, put A=G', and assume the conjugation action of G on A has image an elementary abelian p-group of rank at least two. Then:

* Every finite regular G-cover of the four-cell ladder has a simple power-of-two cycle, for **every prime p**.
* Every finite regular G-cover of K4 has such a cycle for **every odd prime p**.

The result applies to a larger graph when a component of its restriction to the stated small base has the corresponding deck condition. There is no splitting requirement or parity assumption on A. In particular the normal kernel in this theorem need not be abelian; the theorem uses the action kernel, not a choice of abelian subgroup with elementary quotient.

## A compatible-barbell lifting criterion over the action quotient

Let N=C_G(A). It is normal and nilpotent of class at most two: the commutators of elements of N lie in A and commute with N. Pass to the regular quotient cover by G/N. A closed loop in the quotient has an actual return gain in N, even after transport to another basepoint. If two such loops have collinear raw exponent vectors in the normalized chord labels, the two corresponding actual return gains X,Y commute. Indeed there exist coprime integers a,b with a times the first exponent vector plus b times the second equal to zero. Therefore X^a Y^b belongs to A, which both centralize. Because [X,Y] is central in N, commuting with X and with Y gives [X,Y]^b=[X,Y]^a=1, hence [X,Y]=1. If one vector is zero the same claim follows directly. Bridge transport does not change either exponent vector.

Thus two projected disjoint dyadic cycles with collinear raw exponent vectors, joined by a path of length d with 2(L1+L2)+4d dyadic, give a simple dyadic cycle in the actual cover. The [barbell proof](../erdos-gyarfas-all-class-two-covers/PROOF.md) only needs commuting actual return gains: handle a trivial gain or two gains equal up to inverse directly, and otherwise the four endpoint sheet states are 1,X,Y,XY and distinct. This remains valid when the whole kernel N is not abelian.

## A small class-two base needed in the atlas

Every finite regular cover of the singly subdivided tetrahedron by a class-two deck has a dyadic cycle. Remove the normal Sylow 2-subgroup first, just as in the other finite nilpotent cover results. Normalize the tree formed by 0–4–1, 0–2, 0–3 when the subdivided edge is 0–1. If the three remaining gains commute, use the [abelian subdivided tetrahedron proof](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/proof/). Otherwise select a noncommuting pair. The pair (1–2,1–3) gives T(2,2,2), and either other pair gives T(1,2,3), after pruning the unused tree leaves. Both are shapes with direct odd class-two local witnesses in the [six-base packet](../erdos-gyarfas-six-cubic-class-two-covers/PROOF.md). Thus this small base can be used along with K4, K3,3 and the triangular prism whenever a chart is lifted through N. The initial power-of-two quotient lift preserves simplicity.

## Apply the finite atlases

* At p=2 for the ladder, all 51 noncyclic profiles in the [elementary-two atlas](../erdos-gyarfas-elementary-two-abelian-kernel/PROOF.md) have a compatible barbell. All but one already have collinear exponent vectors, and this packet supplies and checks an alternate compatible barbell for that row. The K4 case at p=2 is not asserted here.
* At p=3, the noncyclic profiles of the [K4 atlas](../erdos-gyarfas-k4-elementary-three-abelian-kernel/PROOF.md) and [ladder atlas](../erdos-gyarfas-prime-three-central-quotients/PROOF.md) either have a uniform dyadic chart of one of the small bases above or a compatible barbell. The three rank-two rows still absent from the first ladder table have compatible barbells in its [completion packet](../erdos-gyarfas-all-class-two-covers/PROOF.md). In all twelve barbell cases the raw exponent vectors are collinear. Charts are lifted as class-two N-covers and the local cycle is scaled by the dyadic path length.
* At p=5 take two normalized gains independent in the action image. In the resulting four possible rank-two local templates, the [elementary-five packet](../erdos-gyarfas-elementary-five-abelian-kernel/PROOF.md) has compatible barbells. Their two projected cycles have collinear raw exponent vectors in every case, so the same criterion applies. No rank-one exception enters this argument.
* At p=7 take an independent pair. For the K4 local theta use the scale-16 uniform K4 chart in the [nilpotent tetrahedron proof](../erdos-gyarfas-k4-all-finite-nilpotent/PROOF.md). In the ladder use the scale-32 uniform K4 charts for its adjacent theta and one-edge bridge barbell in the [elementary-seven packet](../erdos-gyarfas-elementary-seven-abelian-kernel/PROOF.md); on the two-edge bridge barbell use the earlier [integral ladder chart](../erdos-gyarfas-prime-eleven-nilpotent-ladder-covers/PROOF.md), whose excluded primes do not include seven. The restricted N-cover of each chart is class two.
* At every p≥11 the [large rank-two quotient theorem](../erdos-gyarfas-large-rank-two-abelian-quotients/PROOF.md) already applies to the nilpotent kernel N.

Run node verify.js to recheck the raw exponent pairs against the adjacent atlas files and the alternate characteristic-two barbell. The claims concern regular covers of the stated small bases, or a component of a restriction satisfying the hypothesis. The unrestricted conjecture and end-to-end Lean formalization are not claimed.

## Characteristic three includes all ranks

For p=3, the same regular-cover conclusions hold for elementary conjugation image of any rank, including zero and one, without parity assumptions on A. First discard the Sylow 2-subgroup of A, normal in G. The remaining derived is odd abelian and its conjugation image is a quotient of the old one. At rank zero the deck has class at most two; at rank one use the [full nonsplit ladder](../erdos-gyarfas-ladder-all-nonsplit-cyclic-three/PROOF.md) or [tetrahedron](../erdos-gyarfas-k4-nonsplit-order-three-action/PROOF.md) theorem. At larger rank use the result above. The normal 2-subgroup lift preserves the dyadic length property.
