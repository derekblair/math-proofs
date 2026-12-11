# The 20-correction case cannot have just two ordinary corrections

For the [23-point, distance-158 six-point affine-basis minimum cut](RANK-EIGHT-D158-TWENTY-THREE-POINT-SIX-BASIS-AT-LEAST-EIGHTEEN.md), 20 centered corrections cannot split as 18 on phase support and two on the ordinary half. This is a short analytic exclusion with a separate exact check, not a Lean proof.

The ordinary and support correction XORs agree. An interior radical requires both XORs zero, which is impossible with two distinct ordinary sites. For a transverse radical each XOR is the seventh axis, so the two ordinary sites share one low label x. The distance-158 budget of twenty is exhausted; both corrections therefore align in a nonzero centered cell, with the same sign f at x. The ordinary low Walsh value is V(y)=2f times the character at x.

With the normalized six-point affine-basis chart, the low centered Walsh value A is 36 at y=15,23,27,29,30,31. At each such frequency put t=U+V for the total correction Walsh value and s for the phase sign. Its transverse mate has Walsh value t−2V and uses the same phase sign. Hence s(36−3t) must be in {6,−2,−10,−18} and s(t−2V) in {−2,6}.

If V=−2, the first expression equals 48+6 or 48−18 when s=1, and −48+6 or −48−18 when s=−1. None belongs to the first palette. Therefore V(y)=2 at all six peak frequencies. Their differences with y=31 are the five coordinate vectors, forcing x=0. But the normalized centered row is zero at x=0, contradicting alignment.

The [independent arithmetic check](w136-m23-min6-r5-k20-b18-two-ordinary-2338.py) verifies the named peaks and all 21 possible aligned cells. Other split counts at 20 are not addressed here.
