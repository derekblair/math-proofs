# Three switches are strictly suboptimal for the continuum four-survivor channel

Input is a measurable binary signal on [0,1]. The channel draws four independent uniform times, sorts them, and outputs their four bits in that order. A switch means a boundary between successive constant runs; at most three switches means a signal equal almost everywhere to one with at most four runs. Capacity here means the supremum of mutual information (nats per channel use) over input priors on the indicated class. We prove the following strict separation:
```
capacity of the at-most-three-switch family  <  1.20255 nats,
achievable in the unrestricted family        >  1.20270 nats.
```
The gap is greater than 0.00015 nats (>0.000216 bits). The second bound is attained by an explicit prior on finitely many pure binary signals, not merely by a limiting randomized signal. This is not an exact full capacity formula, a theorem about iid deletion, or a Lean formalization.

## The complete short-input upper bound

By bit complementation we may take any at-most-three-switch signal to start with zero. Zero lengths allow shorter words. Let its run lengths be (a,b,c,d) with nonnegative entries summing to one and successive bits 0,1,0,1. The full simplex is covered by the following continuous cube parameterization:
```
a=x, b=(1−x)y, c=(1−x)(1−y)z, d=(1−x)(1−y)(1−z),
where (x,y,z) ∈ [0,1]^3.
```
Every vector in the simplex is represented, including the faces where a ratio denominator is zero. The count vector (i,j,k,l) of selected times falling in the four runs has probability `4!/(i!j!k!l!) a^i b^j c^k d^l` for i+j+k+l=4 and outputs the ordered pattern `0^i 1^j 0^k 1^l`. Thus each row coordinate P_s is a polynomial sum of positive multiples of
```
x^i(1−x)^(4−i) · y^j(1−y)^(k+l) · z^k(1−z)^l.
```

Use the six reversal/complement output orbits in order (0000,0001,0010,0011,0101,0110); their sizes are (2,4,4,2,2,2). Let Q be constant within each orbit and have orbit masses
```
(601066433,202430237,29488813,151496712,704507,14813298) / 10^9.
```
The exact replay proves D(P||Q)<1.20255 for every row associated with a point on the parameter cube. Reversing and then complementing reverses the run lengths and preserves the divergence, so it suffices to cover a≥d. A box skipped by symmetry verifies a<d at every point of the box. Every remaining box is either fully certified, or bisected at its exact dyadic midpoint on the next axis cyclically. Child boxes cover their parent, including endpoints. Hard limits make unresolved coverage a failed run.

For each coordinate of a given box, outward interval bounds for the polynomial row follow from the fact that u^A(1−u)^B on [0,1] has its minimum at an endpoint and its maximum at an endpoint or (when A,B>0) u=A/(A+B). Its derivative is A u^(A−1)(1−u)^B−B u^A(1−u)^(B−1), with zero-coefficient terms omitted; this also provides an interval enclosure for each of the three partial derivatives of each polynomial. Bounds are clipped to [0,1] for probabilities only. Complement and reversal are symmetries of Q, so the other start bit and the omitted half are covered.

There are two valid divergence upper tests on a box. First, each convex function φ_s(p)=p ln(p/Q_s) with φ_s(0)=0 is bounded above by the larger value at the endpoints [L_s,U_s] of its probability interval. Second, pick any fixed slope m_s (the implementation approximates the derivative at the interval midpoint, but its exact value may be arbitrary). Convexity gives the affine majorant
```
φ_s(p) ≤ m_s p + max(φ_s(L_s)−m_s L_s, φ_s(U_s)−m_s U_s).
```
Take directed upper enclosures of those intercepts. For the polynomial `g=Σ_s m_s P_s` use the value at the exact box midpoint plus the dot product of its interval gradient with the interval displacement. This is valid by the fundamental theorem of calculus on the line segment inside the box. Crucially, this uses common signed slopes for the weighted gradient instead of maximizing all coordinate errors independently. The exact box test succeeds only if one upper endpoint is strictly below the rational threshold.

For any prior on the short input class, the identity `I(X;Y)=E_X D(P_X||Q)−D(P_Y||Q)` bounds its mutual information by that common finite covering upper bound. Even with an arbitrary non-finite prior, the identity holds by finite output and positive Q. This completes the information-theoretic upper implication without optimizing the input via sampling.

## A strict, finite, pure-signal lower witness

For the five representatives below, distribute their listed weights uniformly over complement/reversal orbits. The rational weights, in order, are (534962,363729,10550,68793,21966)/10^6.
1. A constant input.
2. Two runs with lengths (1/2,1/2), starting with zero.
3. Divide [0,1] into 10^6 equal cells; set the first half of each cell to zero and the second half to one.
4. Three runs starting with zero with lengths (26,27,27)/80.
5. Three runs starting with zero with lengths (27,26,27)/80.

For the calculation initially replace the third row by the uniform law U on all sixteen outputs. The other rows are exact multinomial rational probabilities as above. The symmetrized output marginal is obtained by replacing each orbit's coordinates by their mean and taking the rational mixture. The replay bounds its entropy minus the weighted row entropies with directed integer intervals.

The actual third row has total variation at most δ=6/10^6 from U. On the event that the four selected cells are distinct, their independent within-cell bits remain fair and independent after sorting by cell. By a union bound, the complement of this event has probability at most choose(4,2)/10^6. Reversal or complementation preserves the variation bound, and averaging or mixing does not increase it. With w=10550/10^6 the output marginal variation is at most wδ. On 16 output symbols and any distance e, maximal coupling yields `|H(P)−H(P')| ≤ h(e)+e ln 15`: condition on the disagree indicator, and the wrong symbol can take at most 15 possible values given the other. Use the increasing bound `f(u)=u(1+ln 15−ln u)` for 0<u≤1, which dominates h(u)+u ln 15. The total mutual-information loss is at most f(wδ)+w f(δ). The replay verifies that the resulting achievable mutual information still strictly exceeds 1.20270 nats.

## Arithmetic and replay

Run `node check.js` (standalone Node 18+). The replay uses BigInt floor and ceiling on scale 2^48 for every interval operation. For logarithms, normalize x=2^h v with 1≤v≤2, then take sixteen nonnegative terms of 2 atanh((v−1)/(v+1)). The normalized variable has at most one scale-unit error; its square has error at most two units. The powers used in the atanh series have error at most three units since their error recurs with factor at most 1/9, plus one rounding unit and at most one third times the square error. Each of the sixteen divisions rounds down by at most one unit, so twice the sum of rounding errors is at most 128 scale units. The omitted tail is bounded by 2(1/3)^33/[33(1−1/9)], less than one scale unit. The code takes an upper slack of 200 units and adds h ln 2 with sign-aware bounds. All box decisions and the lower-margin check are therefore invariant under the floating-point environment; the bounded loop indices and small multinomial integer coefficients are exact integers. Independently, 80 row coordinates are checked by literal ordered samples with replacement from eight equal cells, for five different run shapes. The calculation is unrelated to asymptotic iid-deletion capacity.
