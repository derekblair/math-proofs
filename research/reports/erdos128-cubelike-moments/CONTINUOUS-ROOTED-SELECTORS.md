# Continuous rooted selectors and exact quadratic separation

**Status:** written reduction and exact finite arithmetic. No general bound, Lean proof, or priority claim.

For fixed amplitude, tangent, sign and root type, the [uncolored sparse-half coefficient](UNCOLORED-ROOTED-HALF-POLYNOMIALS.md) is a quadratic polynomial in the selector values assigned to the adjacency profiles. This remains true after averaging over roots, extending to level eight, and evaluating against any fixed finite host distribution. Thus continuous selectors introduce no extra sample vertices; only the coefficients change. A rooted induced matching has at most nine adjacency profiles, since a vertex cannot be adjacent to both endpoints of either edge.

## Exact separation on a profile box

Write the coefficient as x^T M x + l^T x + c, with M symmetric and rational. Minimize it over [0,1]^d by enumerating the 3^d face descriptions (zero, one, free for each coordinate). On a face with free set F and fixed coordinate vector y, solve the stationarity system

    M_FF x_F = -l_F/2 - M_F,Fc y_Fc.

Evaluate the unique solution if it is in the box and skip a singular system. No positive semidefinite test is needed to accept a candidate value: every retained point is feasible. To see why skipping singular systems is sound, start with a global minimizer having the fewest fractional coordinates. It is stationary in the interior of its own face. If the restricted M is singular, move along a nonzero null vector within the face. Both the linear and quadratic changes along this vector are zero, so one can reach the first box boundary with the same objective and fewer fractional coordinates, contradiction. Vertices are included with an empty free system. This gives exact rational separation in O(3^d d³) field operations by elementary elimination. It is an active-face search, not a new general quadratic-programming rate.

## An instance where binary selectors miss a valid inequality

On the [Higman–Sims fixture](SPORADIC-ROOT-OBSTRUCTIONS.md) every induced-matching root tuple has the same profile signature up to naming. A binary selector marks a union A of cells; the two-value fractional half then takes constant fractions on A and its complement. Optimize the feasible contrast on each such A by its interval endpoints and, if convex, its internal stationary point. The exact minimum is 3125/14 edges, strictly greater than 221. The unrestricted profile optimum is 220 edges. Analogous exact two-value minima are 5047/81 on Gewirtz and 41503/320 on M22, compared with unrestricted profile optima 8509/144 and 128 respectively.

Using the replay's roots (0,1,24,29), take selector values 1 at masks 0 and 2, 2/5 at mask 1, and zero on other masks. This selector has mass 1/2 and directly gives the 220-edge half. With target c=221/10000, amplitude 1 and tangent t=1/200, it gives the strictly negative uncolored coefficient -23/500000. Exhaustive exact minimization of that same polynomial on the nine-dimensional box gives

    continuous minimum  -150367/2589500000
    binary minimum        22283/12500000

The [replay](check-quadratic-box.py) uses the existing exact fixture, and includes a singular stationary-fiber control. Run from this directory:

```sh
python3 check-srg-root-profiles.py --emit-hs | python3 check-quadratic-box.py
```

This establishes a strict improvement in separation power at fixed order, not an improvement to the best overall sparse-half bound. On the 410-host search, adding all 51 symmetry-reduced binary induced-matching masks, 65 density localizers and floating candidate continuous selectors has not yielded a separating rational certificate. That search is not a completeness or infeasibility statement. In particular an optimizer's real-valued guess is not admissible as proof unless the chosen rational profile and resulting host coefficients replay exactly.

## Why the binary-only search stalls at the pentagon

The [balanced pentagon replay](check-c5-pair-localizer.py) gives a genuine obstruction to combining **only** binary selectors on up to two roots with any induced-matching-rooted selectors. On the balanced C5 blow-up, the best centered half from every binary two-root profile is 1/36. The replay uses all 25 ordered base-root pairs, including repeated clone classes, and all 16 binary assignments to the possible adjacency profiles. This covers arbitrary feasible contrasts, not merely the most convenient one. No root tuple induces a matching of two edges, even in a blow-up: an edge and any disjoint edge either meet through a cross adjacency in the pentagon or use a common base class, which itself forces a cross edge via one of the endpoints' neighbors. Hence induced-matching-rooted contributions vanish. Exact two-level computations and every genuinely universal flag inequality hold on this example, so they cannot alone produce a strictly separating certificate for any c<1/36. This is an obstruction to that restricted certificate family, not to colorless certificates in general.

A simple fractional pair selector removes this obstruction. For a nonadjacent ordered pair, use profile weights a(00)=1, a(01)=1/2, a(10)=a(11)=0. If the roots are in two different base classes on C5, this gives mass 1/2 and cost 1/50. If they are clones of the same base vertex, their exclusive cells are empty. Multiply the uncolored necessary coefficient by the mass of the exclusive cells, which is always nonnegative. This factor uses one extra extension slot (seven vertices total). It is zero for same-class roots and 2/5 for distinct nonadjacent base roots. At c=0.0253, r=1 and t=1/20 the exact unconditioned root average, with nonedges selected, is -283/625000. Thus the localized continuous pair family refutes the previous pentagon obstruction at this target without any root colors. It has not yielded a general certificate.
