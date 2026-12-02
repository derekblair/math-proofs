# Log-concavity and total positivity do not imply the adjacent threshold

There is a uniform law on a full-dimensional convex subset of the unit cube that is MTP2 and has

    Pr(Z<X) = 21/64,   Pr(Y<Z) = 9/28,   Pr(Y<X) = 573/1600.

Thus the strict majority order is X,Z,Y, both adjacent minorities are below one third, and the outer pair is balanced. This is **not** an actual poset counterexample. It shows that even two simultaneous geometric properties of order-polytope measure do not suffice for this proposed shortcut to the 1/3–2/3 conjecture.

## An explicit convex sublattice

Let (a,b) be uniform on the triangle with vertices (1/3,-1),(-1,1/3),(4/3,4/3). Independently choose s uniform on [-1/4,1/4], and set

    Z = 1/2 + a/8,    Y = Z + b/32,    X = Z - a/32 + s/32.

This affine bijection has constant nonzero Jacobian. Its image is a three-dimensional convex body inside the open unit cube; the six extreme vertices directly satisfy the cube bounds. Equivalently its defining inequalities are

    (3/4) Z + 1/8 - 1/128 <= X <= (3/4) Z + 1/8 + 1/128,
    (3/4) Z + 5/48 <= Y,
    (19/12) Z - 25/72 <= Y,
    Y <= (31/28) Z - 5/168.

Because all slopes are nonnegative, each inequality is preserved by the coordinatewise minimum and maximum. The support is a sublattice and the constant-density indicator is MTP2 in the [Karlin–Rinott sense](https://www.sciencedirect.com/science/article/pii/0047259X80900652). Uniform density on a convex set is log-concave. Additionally given Z the conditional X and Y are independent uniforms on their separate intervals. Uniform [order-polytope measure](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf) is also convex and has sublattice support, but not every such support is an order polytope. In particular the defining slopes here are not the homogeneous comparison inequalities of an order polytope.

## Exact probabilities

On the entire interval [-1/4,1/4], the triangular cap at a<t has area ratio (9/28)(1+t)^2 by similar triangles. By symmetry the same holds for b. The cap at a+b<t has ratio 1-((8-3t)/10)^2: its complement is the triangle at the top vertex. The short and long events above correspond respectively to a<s, b<0, a+b<s. Average the quadratic cap formulas using E[s]=0 and E[s²]=1/48 to obtain the three stated rationals.

## Full cube support is not enough either

Add independent Gaussian noise of small positive variance in each of the three coordinates, then condition the result to lie in the unit cube. The joint law of original and noisy coordinates is MTP2: the original density is MTP2, and each noise transition kernel has positive mixed log term proportional to xy. Products preserve the lattice inequality. Marginalization preserves MTP2 by [Fallat et al., Proposition 3.4](https://arxiv.org/abs/1510.01290). Log-concavity follows by Prékopa's marginalization theorem applied to the same joint density. Conditioning to the cube preserves both because the cube is convex and a sublattice. The resulting density is smooth and positive in the open cube. As noise tends to zero, the three strict probability inequalities persist, since none of their equality boundaries has mass under the original law and the original support lies inside the open cube. This smoothed law need not retain conditional independence.

The Lean companion verifies the meet/join implications for affine monotone halfspaces and the exact rational thresholds. The independent replay uses rational half-plane clipping and triangle areas, not random sampling. Graph-realization and the actual adjacent-majority conjecture are not established. No priority claim is made.
