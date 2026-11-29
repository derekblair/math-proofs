# Jump Number parameterized by clique-width of an acyclic presentation

**Theorem.** Given a directed $k$-expression of length $L$ for a DAG
$D$, let $P$ be its reachability poset. In deterministic
$f(k)L^{O(1)}$ time, compute Jump Number of $P$ and the number by
cardinality of feasible required-bump sets. An optimal set, and
rank/unrank in a canonical expression-annotation order, are also
available. The DAG need not be reduced or transitively closed.

**Corollary.** The same problems are fixed-parameter tractable
by the clique-width of the *undirected cover graph* of $P$, even
without an expression supplied. The reduction converts an
undirected $k$-expression of the Hasse graph to a directed
$4k$-expression for its actual Hasse orientation, given that orientation.

Here a required set consists of covers that must all occur in a
linear extension as consecutive comparable pairs. Extra bumps
are allowed. The theorem does not count optimal linear extensions
or claim an arbitrary-binary-edge-weight algorithm.

## 1. Ports for feasible bump sets

At any subterm with vertex set $V_a$, vertices of a common base
label have identical outside in-neighbors and identical outside
out-neighbors in the final $D$. The first operation making any
outside vertex meet both is a disjoint union; every future
relabeling acts uniformly on the common label, and each edge-add
operator is uniform on current labels. No internal twin assumption
is needed.

Fix a feasible required set $S$. Its selected indegree and
outdegree at each vertex are at most one. Call an inside vertex
an outgoing port if it is the start of an edge of $S$ leaving
$V_a$, and incoming port if it is the end of an edge of $S$
entering $V_a$. There is at most one port of each kind per base
label. Suppose for example $a\to x$ and $b\to y$ are selected,
$a,b$ inside sharing a label, $x,y$ outside. All four vertices
are distinct by the cut and degree bound. The outside-twin
property gives both presentation arcs $a\to y$ and $b\to x$.
In a linear extension realizing $S$, the pairs $(a,x)$ and
$(b,y)$ are disjoint two-position intervals; whichever interval
comes first has its last vertex preceding the first vertex of the
other. If $(a,x)$ comes first then $b\to x$ is backwards; if
$(b,y)$ comes first then $a\to y$ is backwards. This argument
also covers the case that both selected pairs belong to the same
longer bump block. Incoming ports use the same proof with
the common final in-neighbors. The two kinds of flags may coexist
on the same original vertex.

Every cover of $P$ is an actual $D$ arc, since a path of length
at least two would give an intermediate element. The swapped
arcs in the argument do not have to be covers: their only needed
property is to impose precedence. This is why an arbitrary DAG
presentation is allowed.

## 2. Grammar and final verifier

Along the expression add a second directed relation $S$ and
two unary flags per vertex, for its as-yet-unclosed incoming
and outgoing slots. At the creation of a singleton independently
choose whether to open each slot. At a unary edge-addition
change only the original relation $E(D)$; at a relabeling
update base labels and reject if the new label has more than
one remaining flag of a given direction.

At a binary disjoint union use disjoint temporary child palettes
so each current slot is named by child, base label and direction.
Choose a set of compatible cross pairings of outgoing slots
to incoming slots in opposite children. Each slot participates
at most once. Add the corresponding ordered pairs to $S$ and
clear precisely the used flags. Combine the remaining slots
and reject more than one of a direction per parent base label.
Capacity is checked after these pairings, not before. A selected
pair may be absent from the original arc relation at this time,
as parent edge-add operators can create it later; cover
membership is a test only at the completed root.

A graph vertex has at most one selected edge of each direction,
since each of its two slots can open and close once. For a fixed
feasible $S$, its singleton opening choices are determined by
its selected degrees, and each selected edge closes at exactly the
lowest union where the endpoints meet. The pairing set at this node
is forced; there is no extra order of adding its edges. At every
subterm any still-open flag is exactly a genuinely exposed port,
so this is a valid annotation by §1. Conversely every complete
annotation with closed ports determines exactly its selected
relation. Thus annotations do not multiply an already fixed
solution.

The root verifier is a fixed MSO1 sentence. Using vertex-set
quantification, reachability in a directed relation $R$ is
expressible by testing that every cut containing the start
and omitting the end has an outgoing $R$ arc. Derive the cover
relation $C$ from reachability in $D$ and absence of an
intermediate vertex. Require every $S$ edge to lie in $C$,
and require the selected degrees and root closed-slot condition.
In the auxiliary relation
$B(u,v)\equiv C(u,v)\lor S(v,u)$, disallow a $B$-path from $v$
to $u$ for every unselected cover $u\to v$.

To check the last condition, selected covers form directed
paths, and are traversable in both directions in $B$. In the
quotient that identifies each selected path into one block,
a directed cycle exists precisely when some unselected cover
returns backward in $B$. No unselected cover can have both ends
in one selected path: a different cover within a path would
shortcut at least two covers. A topological order of an acyclic
quotient, expanded along each selected path, is a legal linear
extension realizing $S$; the converse follows by contraction
of the consecutive blocks in a realizing extension. This is the
usual Hasse path-contraction criterion underlying the treewidth
jumps algorithm (#196).

The enriched grammar operations are disjoint union and
quantifier-free relation/predicate rewrites using $O(k)$ unary
names. For instance pairing two slots adds the Cartesian product
of two singleton slot predicates to the second directed relation.
The standard effective MSO type automaton for such operations
is deterministic once the input operation and its local annotation
are given, as in the matching-port automaton ([draft #198](https://github.com/derekblair/math-proofs/pull/198)). Keep one
histogram polynomial per state, increasing its degree by the
number of newly paired slots, adding alternatives, and multiplying
the child polynomials at each union before its degree shift.
Its coefficients count annotations exactly, since there are no
nondeterministic runs of the verifier for a fixed annotation.
The degree is at most $n$ and coefficient bit length polynomial.
The highest nonzero cardinality is the maximum number of bumps;
subtract it from $n-1$ if $n>0$. For the empty poset the count
polynomial is 1 and Jump Number is 0. Prefix-conditioning a
fixed traversal of annotation operations allows ordinary
rank/unrank of optimal selections in this annotation order,
without requiring port identities to be stored in states.

## 3. From undirected Hasse expressions to directed expressions

Let $G$ be the undirected Hasse graph and suppose a $k$-expression
for $G$ is given. At any subterm a base-label class $X$ has a
common undirected outside neighborhood $Y$. The graph between
$X,Y$ is therefore complete bipartite. Define
$A_x=\{y\in Y:x\to y\}$ in the given actual Hasse orientation.

A directed path of three edges with adjacent endpoints is
impossible in any Hasse orientation: a closing backward
edge creates a directed cycle, and a closing forward edge
cannot be a cover. If $A_b$ is nonempty and
$x\in A_a\setminus A_b$, choose $y\in A_b$. Then
$a\to x\to b\to y$ is such a prohibited path. Hence all nonempty
rows have the same set $A$. If an empty row indexed by $b$
coexists with a mixed row indexed by $a$, choose
$x\in Y\setminus A_a$ and $y\in A_a$ to obtain the prohibited
path $x\to a\to y\to b$. Therefore a base-label class has at
most two exact directed outside profiles. If two are present,
they are respectively pure outgoing and pure incoming within
$Y$. All vertices agree on having no adjacency to the other
outside vertices.

Ignore unary operation nodes of the original parse, retaining
its binary cut tree and labelled leaves. At each cut compute
the exact directed outside profile (all outside in-/out-neighbors)
of every vertex of the cut side inside the subterm. There are
at most $r=2k$ equivalence classes by the preceding argument.
Construct an expression bottom-up, maintaining one live label
for each directed outside profile class. The profile count at
a retained binary/leaf cut is valid even if unary nodes were
omitted, since at least one original subterm at that cut
possessed the base labels used in the bound.

At a union put the live labels of its two children in disjoint
palettes of size $r$. This can be done at width $2r$, without
any dangerous sequence of graph relabels: uniformly permute
the entire syntax of each recursively constructed child term,
mapping its used output labels into the desired palette,
extending to a permutation on all $2r$ available names.
The union then has distinct live labels for every child class.
Between any left and right classes, arcs of each direction
are all present or all absent: the vertices of either class
agree on contacts with every vertex of the opposite child.
Add exactly the present complete directions. A child's
profile restricts to a unique parent outside profile. For
each such parent class choose one currently live preimage
label as its representative, and relabel only the other
labels in its disjoint preimage to it. No other parent class
is affected. Parent live names may lie anywhere in the full
$2r$-name universe, ready for the next syntactic permutation.
This builds a correct directed expression at width at most
$2r=4k$. Computing profile tables and writing all rewritten
subterms takes polynomial time; the expression has polynomial
size. This proves the supplied-expression statement.

Without a supplied term, run the exact rank-width algorithm of
[Korhonen and Sokołowski](https://arxiv.org/abs/2402.12364),
Theorem 1.1, for increasing width guesses. It outputs a rank
decomposition of width at most the guess or proves otherwise,
and converts a successful width-$r'$ decomposition to an
undirected $(2^{r'+1}-1)$-expression (Lemma B.4).
Since $\operatorname{rw}(G)\leq\operatorname{cw}(G)$, only
parameter-bounded guesses are needed, and the resulting width
is bounded in the original clique-width. Then apply the Hasse
orientation conversion and the directed expression algorithm.
This step only needs an undirected expression finder; no
algorithm for finding directed expressions is assumed.

The orientation argument depends on absence of shortcut arcs
and therefore does not prove an analogous width conversion for
the un-oriented graph underlying a general DAG presentation or
for an undirected comparability graph.

**MSO automata reference.** Courcelle, Makowsky, and Rotics,
[*Linear Time Solvable Optimization Problems on Graphs of Bounded
Clique-Width*](https://www.labri.fr/perso/courcell/Textes1/BC-Makowsky-Rotics%282000%29.pdf).

## Replay and Lean scope

The directed-expression replay materializes and verifies 481 actual expressions, including 359 old label fibers that split into two directed outside profiles. Lean checks the exact Hasse two-profile lemma (and the all-in/all-out case), plus the consecutive-position obstruction underlying the directed port rule. The type algebra and full running-time argument are not formalized. No claims about counting realizing linear extensions or arbitrary binary edge-weight optimization by clique-width.

Indexed searches for Jump Number, Hasse clique-width and directed orientations were repeated. Direct Google results could not be inspected; no priority is asserted.
