# Full finite order-two torsion band

Let the two shores have integer levels e and two rows r=0,1, with arbitrary
abelian fiber M. The left-to-right matchings are identity on
(e,r,b), horizontal (e,r,b)↦(e+1,r,b), and the vertical matching
(e,0,b)↦(e,1,b+f_(e,0)), (e,1,b)↦(e,0,Tb+f_(e,1)).
Here T is any common automorphism and all lamps are arbitrary.

There is a simple power-of-two cycle. For finite M its length is at
most 32|M₂|, where M₂ is the 2-primary subgroup. On odd finite
fibers the bound is 32. The
same holds in a marked quotient in which the two rows are distinct
at a fixed e and the e-period modulo the row subgroup is greater
than three, with affine identifications compatible with the model.

## Nontrivial action on an odd fiber

Put D=(T-I)M, of size at least three if T≠I on a finite odd group.
The exact large-image chart has 2,148 nodes. Each tape closes on
its original row, level and shore, has total wrap exponent zero and
Laurent endpoint shift in the inherited relation lattice. It
therefore returns to every starting b. Any same-row, same-level,
same-shore coincidence of equal exponent yields a strict verified
lattice child with the difference and four shifts. Otherwise each
remaining coincidence has exponent gap one and, after dividing
by the lower power, asks (T-I)b=u for a verified right-hand side.
There are at most eight such normalized equations.

If their union covers the fiber then at least |D| distinct normalized
equations are attained, i.e. have u∈D. In particular at least three
formally distinct u are attained. The independent checker tests every
triple (3,648 across all nodes). After projecting the inherited
relations and those three u to M/D, where T=I, each triple gives an
integer combination proving f_(e,0)+f_(e,1)=0 in that quotient
at some level e. No division or oddness is used in this implication.
Thus the return of two vertical moves alternating with identities,
b↦T b+T f_(e,0)+f_(e,1), has a fixed point. The resulting square
uses two distinct rows on each shore and is simple. If there is no
cover, choose a b avoiding the mixed coincidences. Strict verified
descent on the pure collisions handles the other branch. This
also proves the nontrivial case on any abelian M with |D|≥3,
including infinite D (a finite number of distinct cosets cannot cover).

## Translation action and the finite even case

If T=I on an odd group, a 100-node independently checked chart starts
at b=0 with all exponents reduced modulo one. Its strict child
relations use 2-saturation, sound since doubling is injective.
The terminal cases give a simple C16 or the vertical C4 by the
exact two-lamp sum, now with additive linear part identity.
There are 61 tape nodes and 39 vertical branches. The maximum
same-shore e span is three for both charts.

For general finite M project to the odd quotient by M₂. The matching
endpoints remain distinct because their outer steps are distinct in
this period range. Use the [affine dyadic lift](../../cyclic-affine/full-slope-two/README.md)
to obtain the claimed length and simple lifted cycle. No order or
splitting assumption for T is imposed.

The existence statement also holds if M is infinite. The argument with
|D|≥3 has already covered that case. If |D|≤2, write N=T−I. T
preserves D and is identity on it, so N²=0 and 2N=0 and T²=I.
Restrict to the finitely generated T-invariant subgroup spanned by
the lamps and their T-images at the finitely many levels used by the
translation chart. Its 2-primary subgroup K is finite and characteristic,
and N maps the subgroup into K. The quotient therefore has T=I and
has no 2-torsion. The translation chart uses only the injectivity of
doubling, not finiteness, and applies there. Lift the resulting cycle
through the finite fiber K by the same affine orbit argument. The
span criterion applies individually to the literal displayed tapes;
no global horizontal wrap of this smaller subgroup is required.

In the [long marked quotient reduction](../PROOF.md), the normalized
order-two torsion direction has exactly the band above and e-period
|B|/2>3. Thus that reduction and this certificate prove the dyadic
cycle property for every simple finite nonregular metabelian dipole
Schreier cover with marked abelian quotient |B|>49. Shorter marked
quotients and the unrestricted Erdős–Gyárfás conjecture are not
covered. The proofs of the graph charts are exact computational
replays, not end-to-end Lean; Lean verifies the auxiliary lift.

Run `sh replay.sh` with Python 3 and SymPy 1.14.
