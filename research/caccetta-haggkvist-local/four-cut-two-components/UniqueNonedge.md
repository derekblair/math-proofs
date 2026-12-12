# Four-separator with exactly one missing pair

In a minimum saturated positive tilted counterexample, suppose a
four-vertex underlying separator K has only one missing pair {a,b}.
Saturation forces any external cross-component pair to be the
opposite diagonal of an induced directed C4 with both internal
vertices in K. The latter pair must be nonadjacent, hence exactly
{a,b}. Fix a cross pair; this forces its two components' incidences
at a,b onto one fixed pattern, up to reflection:
P → a → Q → b → P. No third component can have the required
opposite signature to both P and Q.

Let c be either of the other two separator vertices, so c is
adjacent to a,b. The mixed case a→c→b contradicts the complete
absence of c-any-P contact it would force: c→p closes
p→a→c→p and p→c closes c→b→p→c. Similarly b→c→a would destroy
every contact to Q. The earlier four-connectivity theorem ensures
each separator vertex touches each component, so c either points
to both a,b or receives from both. In the first case c cannot have
any incoming arc from P or Q, because c→b→P and c→a→Q would
close triangles. In the second case it has no outgoing arc to
P or Q by the reversed argument.

The remaining vertices c,d are adjacent. If both are source-type
then the tail of their connecting arc has indegree zero; if both
sink-type its head has outdegree zero. If one is source-type and
the other sink-type, the arc cannot point sink→source as this
would close a triangle through a. Thus again the source-type
vertex has indegree zero. These contradictions use that the
minimum tilted core is strongly connected (a sink strongly
connected component inherits the tilted violation and otherwise
is a smaller induced violation).

If K has no missing pair then the required induced C4 has no possible
diagonal in K. Together with the exact count-of-components theorem,
a surviving four-vertex separator must split into exactly two components
and contain at least two missing pairs.
