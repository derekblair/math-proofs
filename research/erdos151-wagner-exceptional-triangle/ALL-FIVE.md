# An analytic exclusion in the degree-ten, all-Wagner triangle case

Let \(F\) be a simple \(K_4\)-free graph on 28 vertices with three
exceptional vertices \(x,y,z\) of degree 10, spanning a triangle,
and 25 ordinary vertices of degree 8 whose links are all Wagner
graphs. Assume each exceptional triangle edge has at least four
common neighbors. This is the untyped version of the local structure in the
[triangle packet](../erdos151-support28-surplus-six-ten-ten-ten-triangle-narrow/PROOF.md).
That typed search already prescribes codegree four, while this lemma
needs only the lower bound four and does not narrow the typed case.

We prove the exceptional triangle edge codegrees must all equal
four. The resulting all-four case is not settled here.

## The codegrees are either all four or all five

Write the three edge codegrees \(a,b,c\). In each exceptional link,
the two vertices corresponding to the other exceptions are adjacent
in a triangle-free graph of order 10, so their two neighbor sets are
disjoint. Thus each pair of codegrees sums to at most 10.
Since the ordinary links are cubic (the Wagner graph has degree 3),
every edge incident with an ordinary vertex has codegree 3.
In an exceptional link exactly eight vertices are ordinary, so the
handshake lemma shows that the two extraordinary degrees sum to
an even number. Hence \(a,b,c\) have a common parity. Also the sum
of all edge codegrees is three times the number of triangles,
so \(a+b+c\equiv0\pmod 3\). Using \(a,b,c\ge4\) and the pair
upper bounds, the only options are \((4,4,4)\) and \((5,5,5)\).

## Excluding all five

Assume \(a=b=c=5\). Each pair of exceptions has exactly four
ordinary common neighbors, besides the remaining exception.
The three sets are disjoint: an ordinary vertex adjacent to all
three exceptions would give a \(K_4\). Call their union \(H\);
it has 12 vertices. Each exception has its two exceptional neighbors
and exactly eight distinct ordinary neighbors in \(H\), so the
remaining 13 ordinary vertices, denoted \(Z\), touch no exception.
Each pair class in \(H\) is independent, again by \(K_4\)-freeness.

In a link of an exception, the eight ordinary vertices lie in two
of those pair classes. Each is adjacent in that link to the other
exception of its pair and to no vertex of its own class. Its
link degree is 3, so it has exactly two neighbors from the other
pair class. In the whole graph every vertex of \(H\) therefore
has its two exceptional neighbors, four neighbors in \(H\), and
exactly two neighbors in \(Z\). There are 24 cross edges \(H\)–\(Z\),
and \(F[Z]\) has \((13\cdot8-24)/2=40\) edges.

For \(v\in Z\) put \(S_v=N(v)\cap H\). If \(u\in S_v\), the edge
\(uv\) has exactly three common neighbors. None is exceptional; at
most one belongs to \(Z\), because \(u\) has only two neighbors in
\(Z\) including \(v\). Thus every \(u\in S_v\) has degree at least
two in \(F[S_v]\). This induced graph is triangle-free by
\(K_4\)-freeness and the common neighbor \(v\). Therefore any
nonempty \(S_v\) has size at least four. There can be at most six
such \(v\), because \(\sum_v |S_v|=24\).

Let \(P=\{v\in Z:S_v=\varnothing\}\), \(q=|P|\ge7\), and \(T=Z\setminus P\).
Each vertex of \(P\) has degree 8 in \(F[Z]\). Writing \(e(P)\),
\(e(P,T)\), and \(e(T)\) for the three edge counts inside \(Z\),
\[
 e(P)+e(P,T)+e(T)=40,\qquad 2e(P)+e(P,T)=8q.
\]
Hence \(e(P)=8q-40+e(T)\). Turán's theorem for \(K_4\)-free graphs
gives \(e(P)\le\lfloor q^2/3\rfloor\). If \(8\le q\le13\),
\(8q-40>\lfloor q^2/3\rfloor\), a contradiction. If \(q=7\),
then \(e(P)\ge16\) and the Turán upper bound is exactly 16,
forcing \(e(T)=0\).

In the latter case \(|T|=6\) and every \(S_v\) for \(v\in T\)
has size four, hence induces a four-cycle by its minimum degree
and triangle-freeness. Pick \(v\in T\) and \(u\in S_v\).
The edge \(uv\) has exactly two common neighbors in \(H\)
(the two neighbors of \(u\) on that four-cycle), and no exceptional
common neighbor. Its third common neighbor lies in \(Z\),
is adjacent to \(u\), and therefore belongs to \(T\). This is an
edge in \(T\), contradicting \(e(T)=0\).

Thus the all-five codegree case is impossible.

## Verification

`python arithmetic.py` checks the finite codegree arithmetic,
the Turán inequalities, and the four-vertex triangle-free link step
independently; the main argument above is analytic. No Lean proof,
exclusion of the remaining all-four case, or full Erdős #151 result.
