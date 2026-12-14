# A dyadic cycle in a single affine slit beyond finite linear order

Let F be an abelian group, T an additive automorphism, N=T−I, J=NF,
and a,b∈F. The model has vertices (s,r,x) with shore s∈{L,R},
row r∈{0,1}, and x∈F. In each row retain the identity edge Lx−Rx and
the marked edge Lx−R(Tx+a) in row 0, or Lx−R(Tx+b) in row 1. Also
retain exactly the bridge L0x−R1x, and no second bridge family.

**Theorem.** Suppose doubling is injective in both F and Q=F/J, T+I
is injective in F, d=b−a has Nd≠0 and T²d≠−d, and both projected
shifts u=a+J and v=b+J are nonzero. Then this actual slit contains a
simple cycle of length 4,8,16 or 32. If T³≠I, the proof gives length
8 or 32. No finiteness assumption is made on F or the order of T.

The case T³=I is the independently Lean-checked
OrderTwoSlit.NoTwoTorsion.cubic_dyadic_any_image, in the matching
Cubic-Slit-Full-Lean base and injective-doubling overlay. That proof is
not recreated here. The remaining cases below are a written proof,
with executable exact Laurent and finite model checks in verify.py.

## Two projected ratio exits, with no restriction on T

Use 0 for identity, 1 for marked and 2 for the bridge. The literal
01012012 starts at L0 and returns to L0 with value
T⁻¹x+c, c=b−a−T⁻¹a. If v=2u then c∈J. Choose Ny=c, start at x=Ty,
and T⁻¹x+c=x. The only same-shore/same-row position comparisons in
the projected trace differ by ±u or ±2u, nonzero by assumption.
Hence this is a simple C8. Likewise 01201012 returns with
Tx+c, c=Tb+b−Ta, and is simple and closable when u=2v: pick Nx=−c,
and use deviations ±v,±2v. The independent signed Laurent replay
checks the coefficients, bridge directions, and every comparison.

Below neither ratio holds.

## Generic literal and its exact collision ledger

Use W=20101012012101021020121021010201. It is valid from L0 over every
fiber, and its affine return is formally x: the signed exponent is
zero and both Laurent shift polynomials are identically zero.
For a position, record (shore,row,T^e x+p), where p is an explicit
Laurent combination of a,b. A repeat can only compare like shore and
row. If the exponents differ, order them as e<f and write the repeat
as (T^(f−e)−I)x=T^(−e)(p−q). Denote the normalized right side by R.

There are 28 comparisons of equal exponent. Their nonzero candidates
are signed T-shifts of d or d±T²d, as independently replayed. None
can vanish: Nd≠0 implies d≠0; T²d=d would give (T+I)Nd=0, excluded;
and T²d=−d is explicitly excluded.

There are also 15 monochromatic-row comparisons of gap one and five
of gap two, where the connecting subarc is 0/1 alternating and does
not cross the bridge. They would give a fixed point of a row map
A(x)=Tx+a (or B) or its square. A cannot have a fixed point since u
is nonzero. If A²x=x, set e=Ax−x; then Te+e=A²x−x=0, so e=0 by
injectivity of T+I. The same applies to B. No such comparisons repeat.

For every other comparison, the gap is 1,2 or 3. The exact distinct
right sides, grouped by their augmentation (coefficients of a,b
after projection to Q), are as follows. Duplicate comparisons within
a gap with the very same Laurent right side are counted once.

    gap 1: (-1,0)×4, (0,-1)×3, (1,-2)×4, (2,-3)×1, (-2,1)×1
    gap 2: (-1,-1)×3, (0,-2)×2, (1,-3)×1, (-2,0)×1
    gap 3: (-1,-2)×2, (-2,-1)×1, (0,-3)×1

A collision requires augmentation zero in Q. The single-axis
conditions at gaps 1/2 are impossible by properness and injective
doubling in Q. The positive doubling ratios were already handled.
The remaining conditions and weights are

    A: u=−v      (gap 2, weight 3)
    B: 2u=3v     (gap 1, weight 1)
    C: u=3v      (gap 2, weight 1)
    D: u=−2v     (gap 3, weight 2)
    E: v=−2u     (gap 3, weight 1)
    H: 3v=0      (gap 3, weight 1).

At most four equations are eligible, with weights. If A holds, D
and E force v=0, C forces 4v=0, and H activates a positive doubling
ratio. Thus A can coexist only with B. If A fails and H holds, B
and C are impossible and D,E,H have total weight at most four.
If both A,H fail, D,E cannot coexist (together imply 3v=0), and B,C
cannot coexist (together imply u=0); total weight at most three.

## Use the displacement image of T³−I when it has at least five values

Put M=T³−I, K=MF and S=I+T+T². Then M=SN=NS.
Every active gap-one or gap-two equation determines at most one value
of Nx: for gap two, T²−I=(T+I)N and T+I is injective. It therefore
determines at most one value of Mx=S(Nx). A gap-three equation
determines one value of Mx outright. If K has five distinct elements,
select Mx outside the at most four eligible values. All comparisons
above then certify W as a simple C32.

If K=0 then T³=I, the already verified cubic case. Otherwise K has
no two-torsion since F does not. If no five distinct values exist,
choose nonzero j∈K. The three values 0,j,−j are distinct; any value
outside these would supply two distinct new values k,−k. Hence
K={0,j,−j}, a subgroup of order three. This is the last case.

## The exact three-value K case

Since T preserves K and cannot send j to −j (T+I is injective),
T fixes all of K. Thus MJ=NM(F)=NK=0. In this case J has at least
five distinct elements: otherwise J, also no-two-torsion, is itself
a three-element group or zero by the same ± argument. It is not zero
because K⊆J. If it has order three then T fixes it, giving
K=SJ=3J=0, a contradiction. Also the map S:J→K is onto and has
nontrivial kernel, since otherwise a set of at least five elements
would inject into K. In particular every target Mx in K has at least
two distinct possible Nx values.

* If u=−v, A is present, but the previous ledger shows no gap-three
  equation eligible. We can choose Nx directly to avoid at most four
  active values among at least five.
* If u≠−v and 3v≠0, only D or E can be eligible at gap three,
  excluding at most two values there. At gaps one/two there is at most
  one eligible equation (B or C). Choose a surviving Mx and then choose
  one of its at least two possible Nx values to avoid this last equation.
* If 3v=0 and u≠v, neither D nor E can hold, since −2v=v and
  v=−2u together with 3v=0 forces u=v: from v=−2u and 3v=0 get
  6u=0, hence 3u=0 and −2u=u. Conditions B,C are impossible since
  u≠0 and doubling is injective. Thus only H contributes, and one
  of the other two Mx values suffices.
* The remaining case is u=v≠0 and 3v=0. There are no eligible
  gap-one/two equations. Here d=b−a∈J and Md=0, so Ma=Mb=δ∈K,
  a T-fixed element. For either z=a,b and any integer k=3q+r
  (0≤r<3), T^k z=T^r z+qδ. The exact Laurent ledger verifies that
  all four gap-three right sides receive zero total qδ correction,
  including negative exponents. They are precisely the following
  four values, with c=−(b+Tb+T²b):
      c, c+d, c+T²d, c+d+T²d.
  In F/K, both d and T²d are nonzero: if d∈K then Nd=0, while
  T preserves K and is invertible. For nonzero x,y the list
  [0,x,y,x+y] has no value of multiplicity more than two: 0 differs
  from x and y, and x+y also differs from x and y. Hence at most
  two of the four displayed right sides lie in K. The remaining Mx
  value gives the required simple C32.

This exhausts all possible images of M, with no finiteness assumption
on the original fiber.

## Two unconditional ways to check the abstract hypotheses

* If T has finite odd order r and F has no two-torsion, then T+I is
  injective and T²d≠−d for every nonzero d: apply the odd power r
  to a putative anti-fixed element. Also F/J has no two-torsion.
  If 2x∈J, the additive norm I+T+...+T^(r−1) annihilates J, so
  2Norm(x)=0 and Norm(x)=0. Projecting gives r(x+J)=0; combined
  with 2(x+J)=0 and r odd gives x∈J.
* If F is uniquely 2-divisible and T is unipotent, doubling is
  injective on F/J because halving commutes with T and preserves
  J. For a nilpotent N=T−I, T+I=2I+N and T²+I=2I+2N+N² are
  invertible by the finite geometric series after division by two.
  In particular the theorem covers infinite-order linear actions.
  An integral example without halving is the primitive shear
  T(x,y)=(x+y,y) on Z²: J=Z×{0}, the quotient is torsion-free, and
  both T+I and T²+I are injective.

The theorem concerns the single retained slit with two specifically
matched affine row maps. It does not imply the unrestricted
Erdős–Gyárfás conjecture, and no historical priority is asserted.
