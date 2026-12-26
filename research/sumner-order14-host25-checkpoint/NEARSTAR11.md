# Every near-star orientation of one-sided degree at least n−3 fits in 2n−3, except the pure star

For n≥6, let T be an oriented n-vertex tree of maximum one-sided degree at least n−3 (maximum of indegrees and outdegrees at all vertices). If it is not a pure in-star or out-star, T appears in every tournament on 2n−3 vertices. The known pure star and its dual instead need 2n−2. This theorem classifies just the near-star degree range, not all order-14 orientations.

The separately bundled near-star lemma handles degrees n−2 or larger. We include the argument for exact one-sided degree n−3. Reverse T if necessary, choosing a vertex p sending arcs to exactly n−3 vertices, its outbound children. Precisely two other vertices remain outside this set and p. Write U and L for the chosen host image of p's successors and predecessors, respectively.

## One or two required predecessors at p

If both extra vertices are adjacent to p, both edges enter it. In any host on 2n−3 vertices, at most three vertices have indegree below two by averaging in that set. Delete them and choose a vertex with at least n−3 successors within what remains, possible by averaging and integrality (size at least 2n−6). It has at least two predecessors in the original host, so it seats p.

If exactly one extra vertex z is adjacent to p it is a required predecessor. The other extra vertex x is attached to a neighbor of p. When x attaches to z, use the preceding host choice (at least n−3 successors and at least two predecessors); any arc between two predecessors can be labeled x,z in the right direction. When x attaches to an outward child y, choose a host vertex with an incoming neighbor and at least n−2 successors, as in the elementary mixed-star lemma. Pick the required z among its predecessors, realize y↔x on an internal arc of U, and choose n−4 ordinary forward children from the rest of U. All positions are then distinct.

## No required predecessor at p

Then both extra vertices attach outside p. By the tree condition, the joint pattern after p is either two extra edges independently attaching them to one or two outward children, or a two-edge path starting at one outward child. Any other attachments would leave a disconnected vertex or a cycle through p.

Choose a maximum-outdegree host vertex for p; its outdegree is at least n−2. If |U|≥n−1, both extras can be placed inside U as follows. For two different outward children, realize the two arcs on disjoint pairs of vertices in U. For a single fork or path involving an outward child and both extras, use any suitable oriented three-vertex tree. This always exists in U (order at least five): a directed two-edge path exists already on three vertices, and averaging finds both types of pure two-spoke stars. There remain enough vertices of U to seat the ordinary children since the combined exceptional vertices and outward children number n−1.

If |U|=n−2, the whole host is regular and |L|=n−2. There is a cross arc of each direction between U and L: all L→U would give each L vertex outdegree at least |U|+1 (including p); all U→L would exhaust the outdegree of every U vertex without leaving any arc between members of U.

Use a cross arc to realize the edge between the first extra vertex x∈L and its adjacent outward child y∈U, in the required direction. If the other extra vertex attaches to a different child, realize their edge on any internal arc in U excluding y. If it attaches to y (fork) or to x (path), choose the needed successor or predecessor of that endpoint distinct from p,x,y. Such a neighbor exists because both indegree and outdegree are n−2≥4 and at most two other vertices are forbidden. At most one extra vertex consumes a seat in U, so all n−3 outward children fit alongside it in U. This proves every case.

The independent order-14 literal enumerator starts with p and eleven forward leaves, considers all two edges incident to at least one of the two remaining vertices, tests connectedness, and tries the two signs of each edge. A connected graph with these thirteen edges is a tree. After rejecting maximum one-sided degrees other than eleven, a complete oriented center code modulo global reversal gives the number of additional canonical patterns to which this theorem applies. The frozen constants for degree twelve and thirteen come from the separate near-star audit. These patterns may overlap other upper-bound certificates and are not added blindly.
