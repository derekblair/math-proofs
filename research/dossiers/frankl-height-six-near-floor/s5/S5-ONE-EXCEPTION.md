# s=5 extension of the one-exception proof
This is the same p=1, q in {0,1} branch at t=2n+4. It
uses a paper family reduction and a pinned Lean finite census,
with a separate exact Python corroboration. The family reduction
is not yet formalized end to end.

The s=4 proof applies with D=n+q, r_x=n+4, r_y=n+4-q,
R=n+3, and R'=n+2 in the second trim. The first trim weight
bounds and the projection constraints are unchanged formulas.
We use the full E>=D-4+ceil(m/3), where m is the size of
the F00 top; m>=5 and in particular E>=n-2+q.

No large realized exception: q=0 gives E<=4; q=1 with
h=|V cap B| gives E<=m+h-n+3, so m+h>=2n-6+ceil(m/3).
Since m+h<=2m<=2n-4, this forces m<=6, contradicting that
inequality at n>=13.

Attached: S<=n-b. For b<=4, E<=6-(n-b)+(b-2)(n-b)^2/(4R)
for q=0, or E<=b+1+(b-2)(n-b)^2/(4R) for q=1.
Both are smaller than E_min=n-2+q, using n>=13, n-b<=n
and (b-2)(n-b)^2/(4R)<(n-b)/2.
For b>=5, weighted active count is 3n+8-d-S and per-point
cap n+6, giving d>=n/2+b-1. This contradicts
(d-1)^2<=Wout<=3n+4-b for n>=13.

Atomic: cap after initial trim is b(n+4+q)+2-q.
For n>=64 and b=3, q=0 gives E<=12<n-2; q=1 forces
uv>=R(n-5), implying S>7(n+4)/6 and Wout<=n+11<2D-3.
For larger b>=4, (d-1)_+^2<=Wout<=3n implies d<=n/4 at
n>=64. The cap gives S>=2n+2-d-(n+6)/(b-1).
Thus S>=17n/12>4(n+4)/3 at n>=64. All active rows
have outside quota at least three, hence Wout>=3D-5
(which already contradicts q=0 Wout<=2R). If q=1, then
uv>=R(S-R)>R, so Wout<=3n+4-b-2uv/R<3n-2=3D-5.

Finite atomic n=13..63: the direct integer scout extends
the s=4 census by keeping h=|V cap B| in {b-1,b} and
o=|V\B| in 0..n-b-2. Then m=h+o, all E thresholds use this
true m, and the first W bound is sharpened to
2R+q*m+h+(b-2)uv/R. The true top contributes o outside
incidences as one of the active rows, so another lower bound
is (d-1)_+^2+o+(D-d-1)*g, where g is the sum of the two
exact truncated projection quotas. For q=1 use the same
second trim as s=4, sharpening 2b+P to 2h+min(P,o);
for q=0 remove one row on each side of the exceptional
rectangle after both maxima. Outside B the two selected
rows jointly cover every coordinate; at most one removed
row misses any given point. The changed offset -1 thus
cancels all losses outside B. Inside B losses are exactly
two per point. Therefore the second W upper bound is
2R'+2h+(b-2)(u-1)(v-1)/R' and the second Wout upper bound
is 2R'-2(u-1)(v-1)/R'. The finite scan scout_s5.py checks
an inclusive overscan n=13..65, both q, and finds zero
surviving arithmetic profiles. Its min bound on d follows
directly from (d-1)_+^2<=3n+4-b. The guard m>=5 follows
because at most five sets on four points have size >=3.


## Census and source replay
The kernel bank checks q=0,1, n=13..63, b=3..n-2, d=0..n-b-1.
For any unblocked profile it enumerates u,v=1..R, then o and h
as above. Each arithmetic prefilter uses an inequality necessary
for the original tuple: the atomic cap bounds S below, W and
uv>=R(S-R) bound the product below, and the allowed quota
split i+(g-i) gives an upper bound on S if the total quota
is at most i. Therefore a short-circuited profile could not
have been possible. The actual top cardinality test is
D<=2^m-1-m-binomial(m,2). The Lean check and the direct Python
check use the same exact inequalities but different traversal
and pruning. The Python check also runs n=64,65 as controls,
and its finite d cutoff follows (d-1)_+²<=3n+4-b.

Replay with `bash replay.sh` from this directory.
Lean uses ordinary kernel reduction via `decide +kernel`;
the only reported axiom for each census theorem is `propext`.
The branch assumes the same public height-five, twelve-element
and Vaughan inputs as s=4. No full height-six result follows.
