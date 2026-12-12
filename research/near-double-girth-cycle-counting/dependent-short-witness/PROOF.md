# Mixed rooted traces with dependent short-cycle witnesses

Use the [same input/output model and degree bound](../mixed-fingerprint-rooted-trace/PROOF.md).
The unknown regular vertex-transitive base $X$ has girth $>s$, but now require
only that every inserted edge occurs on some cycle of length at most $s$
in the observed graph $G$. Such witnesses may use other inserted edges.
Neither the witnesses, a removal order, nor $X$ are supplied.

## Recover enough candidate bases

Put $D=\Delta-1\ge2$, $r=\lfloor s/2\rfloor$. For each input edge $uv$, search
in $G-uv$: grow a BFS ball from $u$ to radius $\lfloor$s-1$/2\rfloor$
and a ball from $v$ to radius $\lceil$s-1$/2\rceil=r$. The balls intersect
if and only if the edge lies in a short cycle. A shortest $u$--$v$ path
of length at most $s-1$ has a vertex in both balls, and conversely a hit
gives a walk of length at most $s-1$, from which one can remove loops.
Use adjacency arrays and sparse visited dictionaries (not an $n$-array
reset per call). Exact membership for every edge costs
$\widetilde O(nD^r)$ for fixed maximum degree; let $U$ be the resulting set.

Every short cycle in $G$ meets at least one actual inserted edge $e$,
since it otherwise lies in $X$. Deleting $e$ from the cycle leaves a
path of length at most $s-1$ between its endpoints. Every vertex of
that path lies within distance $r$ of at least one endpoint of $e$.
The bounded degree then gives $|U|=O(iD^r)$ for $i$ insertions.

When $i>0$, extract one actual short cycle (one more bounded BFS or the
two intersecting trees). At least one of its $≤ s$ edges is truly inserted.
Enumerate it as an anchor and choose the remaining $i-1$ edges from $U$.
Then enumerate pure-deletion completions and apply the existing actual-profile
disagreement probes to all candidates. A vector from the true base participates
because the true insertion set is considered. A fake candidate can only be
selected if its complete predicted vector matches the exact queried answers.
One may reject an insertion set that leaves a short cycle, but this extra
test is unnecessary for correctness or the stated time.

For $n>2d$, define
$B=\binom{\binom{2d}{2}}{d}$ (take $B=1$ if $d=0$). For
known $i>0,d$, the total time is
$$
 \widetilde O\big(nD^r+
 s\binom{|U|-1}{i-1}B\,[n(1+(i+d)^2)+(i+d)^3]\big),
$$
where an implementation may replace the binomial by a uniform upper bound
using $|U|=O(iD^r)$. For no insertions use the prior pure-deletion method.
Fixed edits and $s=O(\log\log n)$ still give near-linear time. For two
insertions, the logarithmic-witness exponent stays the same as in the
independent-witness method: soft $O(nD^r)$ for fixed $d$.
For more insertions, the weaker promise can cost more for growing $s$.
No unrestricted mixed-edit or simple-cycle claim follows.

## Strict distinction and a two-switch limit

On a labelled 8-cycle insert $02$ and $03$, with $s=3$. Edge $02$
has the triangle $012$; edge $03$ has triangle $023$ using $02$
and has no independent short witness. Choosing $012$ in the old
arbitrary-cycle deletion algorithm strands $03$ and loses the true base.
The portfolio search above includes the actual pair; the same holds if
one also deletes $56$. The replay checks both against direct trace DP.

For a genuine degree-preserving two-switch with four distinct endpoints,
a cycle of length at most (s<g$X$) cannot contain both inserted edges.
Otherwise removing them leaves two disjoint retained paths forming a
matching on the four endpoints. Reattach the two deleted base edges
instead. If the deleted matching and the path matching differ, their union
is a base cycle of the same length. If they agree, each path closed by its
own deleted edge is a shorter base cycle (a path cannot be the very edge
that was deleted; each resulting cycle is simple and has length at least
three). Both contradict (g$X$>s). Thus this extension does not remove
the original observable-fingerprint requirement for degree-preserving
two-switches. It handles dependencies in more general mixed edits.
