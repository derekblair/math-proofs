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
