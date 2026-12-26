# All signed double-stars embed on 2n−3 tournament vertices

Let n≥4, and let an oriented n-tree have exactly two underlying
nonleaf vertices p,q. Then every tournament on 2n−3 vertices
contains it. This includes all orientations of the true
double-star, not the one-center star. This is a mathematical
upper bound; it is not a claim of exact avoidance thresholds
for each tree, literature priority, or Lean verification.

By naming the two centers assume the actual central arc is p→q.
Let a,b count inward leaves at p,q respectively; c,d count their
outward leaves. Their sum a+b+c+d=n−2. Put A=a+b, B=c+d.

Take p,q as consecutive vertices of a maximum-forward median
order, with L exterior seats to the left and R to the right.
Consecutive vertices point forward. By the median prefix/suffix
property p has at least ceil(L/2) compatible left predecessors,
q at least ceil((L+1)/2)−1=floor(L/2) (the extra known predecessor
is p). On the right q has at least ceil(R/2) successors and p
at least ceil((R+1)/2)−1=floor(R/2) (subtract q).

If d>0, choose L=2A, R=2B−1. Both anchors have at least A
possible predecessors on the left; all a+b entering leaves fit
sequentially. On the right p has at least B−1≥c and q has at
least B. Place p's c leaves first; then q still has d distinct
successors. If a>0 use the exact dual L=2A−1,R=2B. Right
capacities are at least B for both; left q can place b≤A−1
first and leave a for p. Each choice has L+2+R=2n−3.

It remains a=d=0. Because p,q are both nonleaves, c,b≥1 and
c+b=n−2. Thus p is a pure source center and q a pure sink center.
In the host define P={outdegree≥c+1}, Q={indegree≥b+1}.
The complements show V=P∪Q: a vertex outside P has
indegree≥2n−4−c≥b+1, and a vertex outside Q is in P by reversal.

If X=P−Q nonempty, each X vertex has ambient outdegree at
least 2n−4−b=n−2+c≥n−1. Some X vertex has an arc to Q.
Otherwise all outgoing arcs from X stay in X, whose vertices
have ambient indegree≤b, so its induced mean outdegree (equal
to its induced mean indegree) is at most b, contradicting
the lower ambient-degrees of its vertices. Pick such an
arc p→q. p has at least n−2 usable successors after removing q,
and q has at least b predecessors after removing p.
Select q's b leaves first and p's c afterwards.
If Q−P nonempty the exact dual argument selects a q of ambient
indegree at least n−1 receiving from an eligible p.

Otherwise P=Q=V. If some vertex has outdegree≥n−1, choose
it as p and any successor as q; if some vertex has indegree≥n−1
use the dual route. The only remaining hosts are regular:
every in/outdegree is n−2. Some arc p→q has
N+(p) excluding q different from N−(q) excluding p.
If every arc had equality, take any p and two of its
successors q,r (exist since n−2≥2); equality for p→q
would imply r→q, and equality for p→r would imply q→r.
For the selected arc, both free pools have size n−3 and
their union has size at least n−2. Each request b,c is
at most n−3; the two requests total n−2. Hall's two-pool
criterion therefore gives disjoint leaf assignments.

## Pure order15 branch endpoints at actual host49

These are separate zero-D18 1+15 scope validations. The whole
target has eight singleton leaves pointing into p, two explicit
outward singleton reserves, and its unique remaining B15
attached p→q. If B15 is a pure in-star then it has at least
13 inward original nonroot leaves, independently covered
by the prior four-plus-source restoration. If it is a pure
out-star with q at the center, use consecutive p→q in a
host49 median order with L=15, R=32. p left has ≥8 and both
right anchors have ≥16 places for the total p2+q14 outleaves.

For a pure out-star rooted at an original leaf q, write r
for its center; p→q←r, with p's two and r's thirteen
outward leaves. In every median 4-block place p,q,r in
one of the exact allocations checked by pure15.py with
common L15, R30. p has eight left predecessors. The p and
r right pools both fit their own demand and one has at least
15 seats, so their union fits the combined demand. This
covers both directions/choices of root in the pure B15 class.
