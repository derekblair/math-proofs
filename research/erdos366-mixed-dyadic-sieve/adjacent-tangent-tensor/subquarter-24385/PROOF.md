# Full-rank jet tail improves the listing exponent to 0.24385

This extends [the 0.2439 proof](../subquarter-2439/PROOF.md) and the
underlying [0.247 construction](../subquarter-proof/PROOF.md). In the
same bit-complexity model the new expected exponent for exact listing
is 4877/20000 + epsilon = 0.24385 + epsilon, with each nonzero signed
gap fixed. This is a small numerical improvement, an exact dispatcher
replay, not a full implementation or discovery of a cubefull pair.
No priority or Lean claim is made.

## Integrate the rank restriction past the free-grid cutoff

Take rational positive shape c,d, using bidegrees asymptotic to c*L,d*L
in (t,s), respectively. The tensor dimension is asymptotic to T*L²
with T=c*d. Vanishing of the (k+1)st power of the curve equation
Q=s^q t^p−lambda^p on jet columns of transverse order at most k gives
a rank bound, in units of L²,
  U(x) = (p*d+q*c)*x − p*q*x²,
for x<=min(c/p,d/q). This follows by subtracting the dimension of
Q^(floor(x L)+1) times the smaller rectangle from the full tensor
dimension. Put S=p*d+q*c and D=1−2hpq. For z>=hS and D>0, choose the
transverse cutoff x=(z−hS)/D whenever 0<=x<=min(c/p,d/q,z).
Independent columns of normalized weight at most z then number at
most
  L² * (z²/(2h) − (z−hS)²/(2hD)) + O(L),
counting low transverse orders by rank and the others by the
shifted weight triangle. For z<hS, simply use the free count
z²/(2h). The errors are uniform on these bounded intervals.

Take any rational endpoint Z>=hS at which the x constraint holds.
The constraint also holds between hS and Z: x is increasing, and
x−z is nondecreasing since 0<D<=1. Unlike the earlier proof Z need
not stop at the free cutoff sqrt(2hT). Integrate 1 minus the
normalized counting upper bound over [0,Z], discarding the
nonnegative true contribution beyond Z. The resulting mean weight
lower bound, after normalizing each weight by L, is
  B = Z − Z³/(6hT) + (Z−hS)³/(6hDT) + o(1).
It remains valid even if the estimated integrand is negative close
to Z, because the true integrand is nonnegative and still dominates
the estimate. Choose h whenever B without its o(1) is strictly
larger than (c*a+d*g)/2 for the two varying log scales. This is the
ordinary height comparison with the new determinant bound. Use
the same finite degree, exact numerical auxiliary and recovery
arguments as the preceding proofs.

## Exact replay

The table uses a finite rational list of shapes c with d=1, rational
h values, and endpoints Z obtained from an integer-square-root
approximation to the free cutoff plus small rational offsets. Every
stored cap is checked by the displayed inequality exactly. For any
closed affine cell, a constant h is used only if the cell's
weighted upper sum is strictly below the table cap. The original
McCormick alternative remains available. The all-CRT-pair branch
test and expanded orientation options are unchanged. The exact
one-linear component degree bound p+q and higher mixed degree
bound 2(p+q) are from the preceding proof.

Run `python3 certificate.py --read certificate24385.json`. The
standard-library replay examines 266 adaptive cells, depth at most
35, 14,678 transcript entries and 10,569 exact positive rational
pruning margins. These prove the finite dispatcher coverage at the
new numerical threshold under the stated analytic arguments.
Unclosed exploratory thresholds at or below 0.24382 do not
constitute lower bounds on other methods.
