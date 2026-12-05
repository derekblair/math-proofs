# One low-crossing centered shell, and why it does not yet compose

This is work in progress toward the **unrestricted** linear exponent
for directed k-DSP. A single cut is dimension-free; the missing step
is a partition hierarchy which retains only a constant number of such
interfaces. Fixed-center recursion on thin shells does not work.

Write q_j for the capped source potential with its cross-label mean
subtracted, translated by an arbitrary fixed center. On a path arc of
label i, its increments obey dq_j <= dq_i and dq_i >= 0. For either
M=max_j q_j or m=min_j q_j, the upward change between any two positions
along a path is at most the change in q_i. For M choose a maximizing
index at the later point; for m choose a minimizing index at the
earlier point. The claim also holds under linear interpolation.

Take a closed centered coordinate cube of radius R>0. Between a
path's first and last geometric contacts with the cube, including
any excursions, q_i grows by at most 2R. The total upward variation
of M and m is therefore at most 2R each, and the total variation of
each is at most 6R: total variation is twice upward variation plus
initial minus final, and the endpoints are in the cube. A concentric
shell of radius r is contained in the union of the level surfaces
M=r and m=-r. Integrate the number of crossings over r in
(R/3,2R/3). For each scalar, its integral is at most its total
variation, by dividing the interpolant into monotone linear pieces.
Summing over all labels, some noncritical radius crosses at most
36k actual path segments in the cube, over the whole shell rather
than separately on every face. This is a one-cut existence lemma,
not a bound on a recursive DP roster.

## Exact thin-shell obstruction

Let N>=4, epsilon=1/(32N), and set q_0(t)=-1/2+2epsilon t,
q_1(t)=1+(-1)^t epsilon and q_2(t)=-q_0(t)-q_1(t) for t=0..N.
Use a unit spine and give each source distances
pi_j(t)=4+t(1-2epsilon)+q_j(t).
Label 0 uses the spine, and sources 1 and 2 each get arcs of those
positive lengths directly to all spine vertices, plus a private
terminal at larger distance. The given distances are exact:
each one-step increment is at most the spine weight. The centered
cube radius is always q_1(t), alternating between 1-epsilon
and 1+epsilon. Any separating cut at this fixed center crosses all
N spine arcs. Thus the robust shell-width assumption in the averaging
argument cannot simply be dropped at each recursion level.

Independent mathematical review covered both arguments. For replay,
`python3 thin_shell_check.py` independently computes rational shortest
distances for six sizes up to N=100. `lean CenteredShell.lean` pins
Lean 4.34.1 for the local integer variation and extremum bounds;
there is no end-to-end Lean claim for the real geometry. The next
step is either a movable-center hierarchy without inherited boundary
accumulation or a different interface representation.
