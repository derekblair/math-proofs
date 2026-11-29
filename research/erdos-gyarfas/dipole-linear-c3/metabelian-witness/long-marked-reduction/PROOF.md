# Long marked quotients: reduction to torsion bands

Let G be two-generated metabelian with generators x,y, A=[G,G], and
H a subgroup of finite index. The bipartite marked Schreier graph has left and right
copies of H\G and edges with labels 1,x,y by right multiplication.
Assume it is simple. Put B=G/(AH), an abelian marked quotient. Let
L be the kernel of (i,j)↦i[x]+j[y] on Z². This argument applies to any
finite B of order >49 (not only cyclic). The lattice classification itself also applies to a rank-one L or L=0.

Permuting the three matchings and translating the right side reselects
the identity matching. For instance choosing x as identity changes
the two other marked displacements to −[x] and [y]−[x].
These coordinate maps and their inverses have entries in {−1,0,1}.
A same-shore difference in the published local certificate has ℓ¹ norm
at most 7 and second coordinate of absolute value at most 3. The latter
is checked against every prefix pair in the supplied certificate.

Suppose a marked gauge has some nonzero l∈L with ∥l∥₁≤7. Any such
short vector in any other gauge lies on the same rational line, after
transport to the first gauge. In fact the determinant of two vectors
both short in their own gauges has absolute value at most 49: expand
bilinearly using the old and new standard basis, each pair determinant
at most 1. An independent pair in L would have nonzero determinant
divisible by |B|, impossible when |B|>49; if L has rank one it is
already impossible. If no gauge has such a vector the local proof
applies directly.

Fix the primitive direction of this line. Its integer perpendicular
represents the three matching displacements on the infinite cyclic
rational factor. Sorting, shifting, and reversing yields (0,a,a+b)
with 0≤a≤b, gcd(a,b)=1. If a=0 then b=1 and two displacements coincide.
Let d be the least positive multiplier of the primitive relation
which actually belongs to L. Choose the endpoint gauge (0,a+b,b),
taking the longer span as the first mark. The collinear generator
is d(b,−a−b). When a+2b>7/d it cannot be short; no independent short
vector exists. The only remaining possibilities with d(a+2b)≤7 are:

* d=1 with (a,b)=(0,1),(1,1),(1,2),(1,3);
* d=2 or 3 with (a,b)=(0,1);
* d=2 with (a,b)=(1,1).

For the first line the actual primitive relation identifies B as a
quotient of Z and an adjacent unit gap gives a marking by level
steps 0,1,k for k=0,2,3,4 (after relabeling). The existing finite
affine charts apply at the published spans (all below 49). For the
third line the endpoint gauge (0,2,1) has relation (2,−4). Neither
that relation nor any other nonzero multiple of it can produce any
collision in the local chart because the second coordinate is bounded
by 3. The chart argument uses this exact absence of colliding prefix
windings, not absence of all short relations as such.

The second line is genuinely not a repeated matching in B. Normalize
the torsion mark to y; then [y] has exact order d, and [x] generates
B/<[y]>. For each displayed integer e and 0≤r<d, use representatives
H b y^r x^e with b∈M=A/(A∩H). The 0 and x moves preserve the fiber
coordinates and x increments e. A y move increments r; before the
wrap it translates by an arbitrary lamp at (e,r). This follows by
rewriting y^r x^e y = c y^{r+1}x^e with c∈A. For a wrap use
y^d=a h (a∈A,h∈H); move h left through the fiber and drop it in
the left coset. The effect is a common additive automorphism T
induced by h⁻¹, followed by a lamp translation. A difference in the
e coordinate of magnitude smaller than the order of [x] in B/<[y]>
cannot artificially identify two same-shore positions. At a fixed e
the residues r are distinct. This is why a chart for the torsion band
may use integer e and the finite residue r without assuming identity
wrap in e.

The primitive finite-fiber cases use the 2-primary lift proved in the
other appendices. An exact independent [three-row chart](three-row/PROOF.md)
supplies the order-three case when the e-period is greater than four. The
[full two-row theorem](two-row/README.md) closes the order-two band with
maximum same-shore e span three and the affine 2-primary lift. For
|B|>49 the measured period |B|/d exceeds these spans. Hence every
simple finite nonregular metabelian dipole Schreier cover with a marked
abelian quotient of order >49 has a simple power-of-two cycle. This
does not treat all finite marked quotients of order at most 49, and the
full graph argument is not end-to-end Lean.
