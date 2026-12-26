# Half-distance 154 is excluded in the remaining quadratic profile

In [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), the [exclusion at half-distance 160](RANK-EIGHT-D160-FINAL-EXCLUSION.md) left only the quadratic-weight-136 profile with half-distances 154, 156, and 158. Here the bound of 154 is ruled out. **Only 156 and 158 remain.** This is a written reduction with exact finite replays and a published code-classification dependency, not end-to-end Lean verification or a solution of the original problem.

The [integer sign obstruction](RANK-EIGHT-D154-EIGHTEEN-ZEROS-NECESSARY.md) leaves exactly eighteen singular zeros (A), including the origin, and no active low-amplitude sites. The previous moment congruences give
[
  igoplus_{ain A}a=0,qquad M=sum_{ain A} aa^{mathsf T}=B_Q^{-1},qquad
  H1_A(d)equiv-2epsilon(d)pmod8.
]
Here (B_Q) is the polar matrix of the nonsingular elliptic quadratic (Q), the moments are binary, and (epsilon=H(-1)^Q/16). The seventeen nonzero columns of (A) span eight dimensions and their binary evaluation code is even. The [recentered obstruction](RANK-EIGHT-D154-QR-COMPLEMENT-EXCLUDED.md) already excludes minimum code distance at least six, by the unique quadratic-residue code and its only possible normalized half. It remains to exclude minimum distances two and four, without assuming the code is quadratic-residue.

## A minimum direction and its exterior points

Choose a minimum-weight nonzero direction (d), of weight (kin{2,4}). The zero cell (Acapker d) spans dimension seven. Otherwise two distinct nonzero linear forms can vanish on it; minimality forces each form to take value one on all (k) exterior points. Their difference vanishes on all of (A), contradicting full span.

Let (w=Md=sum_{d(a)=1}a). Thus (w) is the radical of the hyperplane form, (d(w)=0), and (B_Q(w,e)=1) for any exterior point (e). Choose (e) from (A), so (Q(e)=0). The congruence at (d) and the quadratic Walsh formula (epsilon(d)=-(-1)^{Q(Md)}) imply (Q(w)=1) for (k=2) and (Q(w)=0) for (k=4). In either case (langle w,eangle) is hyperbolic, and its orthogonal six-dimensional summand has an elliptic quadratic (q_6). Write points as ((x,t,s)=x+tw+se). Then (d(x,t,s)=s), and (Q(x,t,s)=q_6(x)+Q(w)t+ts).

## Weight two: exact quotient geometry

When (k=2) the exterior points are (e,e+w). The sixteen interior singular points are exactly ((x,q_6(x),0)) over a sixteen-element set (X) in the six-dimensional summand. The points of (X) are distinct, contain zero, span, and XOR to zero. Its binary second moment (M_6) is invertible. Normalize a basis of six of these projected points to the coordinate vectors. The other nine nonzero projected points are distinct additional columns, whose rows have odd weight by the XOR condition.

The polar matrix of (q_6) is (M_6^{-1}). Let (q_0) denote its quadratic with zero coordinate-linear coefficients. The cross moment between (x) and (t) is zero in these orthogonal coordinates. Consequently the linear coefficient vector (ell) of (q_6=q_0+ellcdot x) is uniquely determined by (M_6ell=sum_{xin X}xq_0(x)). The diagonal moment for (t) also forces (sum_{xin X}q_6(x)) to be odd, since just one exterior point has (t=1).

Enumerate the sorted odd-row matrices, retaining a cover under linear basis exchanges. Of 7,191,239 candidate presentations, 1,310,872 pass the invertible moment, elliptic-type and odd-diagonal conditions before the local basis-minimum filter. Every retained topology fails the full Fourier congruence. For each tested coefficient the replay independently evaluates the original eight-dimensional quadratic Walsh sum and checks agreement with the quotient formula. This excludes the weight-two minimum.

## Weight four: two finite syndrome searches

When (k=4), choose coordinates so one exterior point is (e). Each exterior point has (t=q_6(x)), and the four projected (x)'s are distinct, include zero and XOR to zero, so they form a two-plane (P). Their (t)-coordinates XOR to one because their sum is (w). Thus the polar pairing on (P) is nonzero. Its quadratic restriction is either hyperbolic or anisotropic. In either case an orthogonal change of basis puts (P) on the first symplectic pair of the six-dimensional summand. The other two pairs then have the unique required total quadratic type. This leaves exactly two choices for the canonical exterior.

The interior consists of zero and thirteen of the 55 other singular points with (s=0). For a trial selection, the seven coordinate counts modulo four are specified by the congruence at the seven coordinate vectors, after subtracting the known exterior counts. The 21 mixed pair parities are specified by (M), after removing the known exterior pair contributions. These constraints are only necessary and so can be used without imposing extra unproved identities.

In each exterior type the binary parity equations, including the cardinality parity, give an affine space of dimension 27. Traversing it exactly finds 10,720 or 10,440 selections of weight thirteen, depending on the type. **None** has all seven required coordinate counts modulo four. An independent meet-in-the-middle search works directly with the mixed modulo-four/modulo-two syndrome and exact cardinality, without binary elimination. It covers every split among 38,754,732 left records and 190,876,696 right queries per type, with no matching syndrome.

Decode and unpack the [weight-two quotient replay](w136-d154-min2-quotient-1812.tar.gz.b64) and the [weight-four replay](w136-d154-min4-1812.tar.gz.b64) separately and run `bash replay.sh` with Python 3 and C++20. The independent weight-four hash-table traversal needs roughly 0.8 GB of memory. No timeout or unfinished check is counted.
