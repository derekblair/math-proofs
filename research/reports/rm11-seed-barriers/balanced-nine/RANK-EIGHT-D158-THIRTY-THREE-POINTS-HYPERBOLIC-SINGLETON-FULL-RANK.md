# Hyperbolic restricted rank two forces full singleton rank

Consider the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
If the minimum directions span seven dimensions and their quadratic
digit has polar rank two and weight 32, then at singleton counts
17, 19, and 21 the singleton locations must span all seven dimensions.
This is a written argument for an unsigned necessary condition,
not a Lean theorem or a solution of the original problem.

## Setup

Let $A$ be the singleton locations and $D$ the doubleton
locations. Write $s=|A|$ and $d=|D|=(33-s)/2$.
For a set $S$, use $W_S(y)=\sum_{x\in S}(-1)^{x\cdot y}$.
Use the existing unsigned palette: at a nonzero $y$,
$W_A(y)+2W_D(y)$ lies in `{-7,1,9}` when $q(y)=0$
and in `{-3,5}` when $q(y)=1$.
Here the weight-32 digit $q$ factors as two independent
linear forms. Their coefficient vectors lie in the polar
image of $q$, hence in the span of $A$: the polar
matrix is the sum of the singleton outer products, since
the singleton XOR is zero and the doubletons contribute
no polar term. Use coordinates $q(y)=y_1y_2$.

## At least six singleton dimensions

If $A$ has rank at most five, its annihilator $L$
contains at least three nonzero directions. On them
$W_A=s$, $q=0$, and $W_D\le (9-s)/2$.
By character orthogonality $\sum_{y\in L}W_D(y)$ is
$|L|$ times the number of doubletons in the singleton
span, so it is nonnegative. Instead it is at most
$d+3(9-s)/2<0$ for each of these three counts.

## The sixth dimension cannot be the last

If the singleton rank is six, put $A$ in the inner
hyperplane. At the sole nonzero annihilator direction,
$W_D=2d_0-d$, where $d_0$ is the inner doubleton count.
The palette gives $(d_0,d_1)=(0,8)$ or $(2,6)$ for
$s=17$, $(1,6)$ for $s=19$, and $(0,6)$ for $s=21$.
Here $d_1=d-d_0$ is the outer count.

Write $E$ for the outer sites projected to the six
inner coordinates, injectively. For any nonzero
six-dimensional frequency $y$, the two lifts of $y$
have the same $q$ and $W_A$. Their total spectra
differ by $4W_E(y)$. Thus $|W_E(y)|\le4$ when $q=0$
and $|W_E(y)|\le2$ when $q=1$. In particular $E$
affinely spans six dimensions: otherwise a nonzero
character is constant on $E$ and has magnitude $d_1>4$.
This rules out $d_1=6$, as six points have affine span
of dimension at most five.

For $d_1=8$, affine evaluation on $E$ is a binary
dimension-seven subspace of $\mathbb F_2^8$.
It contains no word of weight one: any such word would
give a nonzero character of magnitude six.
A binary hyperplane avoiding all eight unit vectors is
the even-weight hyperplane. Consequently all $W_E(y)$
are multiples of four, and therefore zero when $y_1=y_2=1$.

Now group $E$ by its last four coordinates $t$.
The values $W_E(1,1,z)$, over all $z$, are exactly
the Fourier transform of
$t\mapsto\sum_{x\in E:\,x_{3:6}=t}(-1)^{x_1+x_2}$.
That transform vanishes, so each nonempty fiber is
balanced and has at least two points. Thus at most four
distinct $t$ occur. Their affine span has dimension
at most three; restoring the two deleted coordinates
gives affine rank at most five, a contradiction.

The rank-seven singleton case remains open; so do other
restricted polar ranks and higher minimum-direction span.
