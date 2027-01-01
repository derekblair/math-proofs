# Tight clique-width dependence for Jump Number on Hasse graphs

**Theorem.** Given a directed $k$-expression of length $L$ for the
actual Hasse DAG of an $n$-element poset, Jump Number can be computed
deterministically in $2^{O(k\log(k+2))}(n+L)^{O(1)}$ time. The same
bound computes the number of feasible required-bump subsets by
cardinality. A supplied undirected $k$-expression for the cover
graph suffices as well. Unless ETH fails, no
$2^{o(k\log k)}(n+L)^{O(1)}$ algorithm for the optimization problem
exists even on height-two posets with a supplied directed **linear**
$k$-expression, or with its undirected linear expression supplied.

The quantitative result assumes that the presented arcs are exactly
the covers. The qualitative MSO automaton for a general acyclic
presentation is separate. Nor is this a fast expression-finder
claim on input specified only by its clique-width.

## Cover sets and rank witnesses

A bump is a consecutive comparable pair, necessarily a cover.
Call $S$ a feasible *required* set if some linear extension
realizes all its members, with possible additional bumps.
The chosen indegrees and outdegrees are at most one. Since the
Hasse DAG is acyclic, the chosen components are directed paths
and singleton vertices. The set is feasible exactly when
contracting each chosen path to one block leaves an acyclic
quotient. A realizing extension contracts to one order of those
blocks, and a topological order expands to a realization.
A cover outside $S$ cannot be internal to a chosen component:
it would shortcut a directed path of length at least two.

Equivalently assign real ranks $\lambda(v)$, equal at the
endpoints of arcs in $S$ and strictly increasing across every
other Hasse arc. Equality on chosen arcs identifies their
components, and strict inequalities on other arcs enforce
quotient acyclicity. Individual incomparable components are
allowed to tie.

## Boundary data

For a subterm with vertex set $V_x$, same-label vertices have
identical final outside out-neighbors and in-neighbors. Uniform
relabelings and complete arc joins above this subterm cannot
distinguish them to outside vertices. Each feasible $S$ thus has
at most one incoming and one outgoing exposed vertex per base
label. Indeed, if $a\to x$ and $b\to y$ are selected with
$a,b$ in the same inside label and $x,y$ outside, all four
vertices are distinct. The swapped arcs $a\to y$ and $b\to x$
exist, neither can be selected because the relevant slots
are taken, and their strict inequalities contradict the two
selected equalities. Incoming slots use the dual argument.
One vertex may occupy both directional slots of its label.

At a subterm guess which directional flags are still open.
An open slot requires a selected edge to outside the subterm.
For each base label, separate the at most two distinct singleton
vertices with open slots from the *ordinary group* of all
other vertices of that label. Store:
- the occupied directional slots and, when both are occupied,
  whether they name the same vertex;
- the ordinary group's nonempty bit, and if nonempty its
  minimum and maximum ranks;
- one rank token per distinct singleton;
- the total preorder, including all ties, on the visible
  rank tokens.

There are at most four rank tokens per base label. Token
values are always actual vertex rank values; they are not
additional independent rank variables. Their exact numerical
values are irrelevant, only the preorder matters. The
algorithm handles minima and maxima of the ordinary group
by their order rather than by tracking names of the attaining
vertices.

## Transitions

Treat the input term as a labelled tree whose leaves are the
original vertices. For each binary union precompute the two
possible directions of actual final arcs between each pair
of child base labels. These cross relations are either
complete or empty in each direction because of the outside
twins property in both children. Original final arcs are
processed exactly once, at the lowest union where their two
vertices first meet. In particular unary arc-addition nodes
require **no** further rank checks: this algorithm uses
final rectangles, not the time of syntactic arc insertion.
The rectangles can be computed from the final DAG and the
term in polynomial time.

At a singleton independently choose whether to open the
incoming and outgoing slot. Any open slots both name that
same vertex; if both stay closed its label has an ordinary
singleton group. The rank is a new visible token with no
restriction.

At a binary union:
1. Temporarily use side-tagged identifiers for the two child
   label sets. Choose a set of cross pairings of open outgoing
   slots to open incoming slots, each used at most once. A
   pair must be an actual cover (present in its final rectangle).
   Record pairings as a set, not an ordering of the choices.
2. Enumerate all weak orders on the union of the child
   rank tokens restricting exactly to both child orders.
   A pair chosen at this union requires equal ranks.
3. In each nonempty actual cross rectangle, subdivide its
   source and target classes into their ordinary group and
   distinct open singletons. For a pair of parts, all its
   arcs are required strict except an individually selected
   singleton-to-singleton arc. For an ordinary source use
   its maximum and for an ordinary target use its minimum;
   a singleton uses its own rank for either. Then all
   unselected arcs of the part-to-part rectangle are
   satisfied exactly when the source maximum is less than
   the target minimum. This also checks all unselected
   singleton-to-singleton arcs, not only arcs placed in a
   provisional pairing list.
4. Close precisely the paired flags. If a vertex has both
   flags, it becomes ordinary only when both have closed,
   and is inserted into its ordinary group once. Unite
   ordinary groups of equal parent base label, taking
   their minimum and maximum over child extrema and newly
   ordinary singleton ranks. Carry remaining flags forward
   and reject any label with more than one surviving
   singleton of a kind. This last capacity check is after
   closing flags, not before.

At a unary base relabeling perform the same coalescing:
combine the groups by min/max, concatenate remaining slots,
reject duplicate slots of one kind under the new label.
No new arc choices occur. These operations leave visible
only the rank values still serving as a designated singleton
rank or ordinary extremum.

At the root require all slots closed. Every possible $S$
determines exactly one leaf flag pattern and each selected
arc is paired at its unique lowest union. Every rank
assignment induces exactly one weak order on all visible
tokens at each state, even if equal values are attained at
many ordinary vertices. Thus the transitions create no
extra witness choices beyond the actual selected set and its
ranks. Conversely each fully successful run corresponds to
such constraints on the original ranks. For realization of
abstract transitions, any two sets of real values with the
same weak order can be mapped to one another by an increasing
reparametrization. This maps all hidden coordinates
consistently within a child, preserving all its rank checks
and extrema. Different children own disjoint actual vertices,
so given a merged order the two reparametrizations may be
chosen independently. This also shows why retaining no data
about ordinary intermediate ranks is sufficient.

The optimization table records the maximum number of paired
arcs (count each pair only at its union). Forgetting extrema
simply projects to the surviving order, with maximum over
preimages. The optimum is the maximum bump count and, for
$n>0$, its difference from $n-1$ in the appropriate direction
is the jump number. The empty poset has jump number zero.

## The signed counting table

Use the same states. Fix specific strictly ordered numeric
values for the visible rank classes (the pins). For each
partial $S$ leading to the state, sum signs over weak-order
cells of hidden rank variables relative to these pins. A
hidden cell contributes $(-1)^d$, where $d$ is the number
of free rank classes not containing a pin. Also multiply
by $(-z)^s$ for $s$ selected arcs processed in the subterm.
Each weak-order cell is an ordered choice in a product of
open gaps. Its signed sum does not depend on the magnitudes
assigned to the pins.

The standard elementary signed-fiber rules are:
- adding a new fixed pin does not change a child's signed
  count: for $a$ new pins in one old interval the coefficient
  for $h$ hidden classes is $[x^h](1+x)^a/(1+x)^{a+1}=(-1)^h$;
- independent hidden child fibers multiply after
  conditioning on common pins, including equalities of
  hidden values across children: the signed merge of chains
  of lengths $h,j$ with ties has total $(-1)^{h+j}$ by
  the signed Delannoy recurrence;
- projecting away an entire visible value class
  multiplies by $-1$, as it becomes one free open-gap
  dimension. Merely dropping one token of a retained class
  does not introduce a sign.

At a union, after fixing a merged visible order, the two
child functions multiply by the second rule, after inserting
the other child's pins by the first. Multiply by $-z$ per
selected pairing. The checks depend only on the merged
visible order. Recompute parent extrema as indicated and
then multiply by $(-1)^a$ for exactly the $a$ distinct
visible value classes that disappear. At a unary relabel
the same projection sign is used. At the root project all
remaining rank tokens (including ordinary extrema) out.
All these operations merely re-express the signed integral
over the actual vertices' ranks; no synthetic degrees of
freedom from rank tokens are counted.

For a fixed feasible $S$, let $b=n-|S|$ be its number of
contracted blocks. Every accepted weak rank order of its
blocks is obtained by iteratively deleting nonempty subsets
of the current sources in the quotient, starting from the
smallest rank. If its rank order has $g$ classes, the sum
of $(-1)^{b+g}$ over all such orders is one: induct on $b$
and use the first source batch $A$, whose additional sign
is $(-1)^{|A|+1}$ and whose possible sizes give
$\sum_{a\ge1}\binom ca(-1)^{a+1}=1$ if there are $c$ sources.
Invalid $S$ has no rank order. Equivalently this is
Stanley's [order-polynomial reciprocity](https://math.mit.edu/~rstan/pubs/pubfiles/22.pdf),
Prop. 2.1, at $q=-1$.
Thus multiplying the final signed polynomial by $(-1)^n$
gives one unit of $z^{|S|}$ per feasible required set, not a
count of rank witnesses or linear extensions.

## Running time and orientation

Each state consists of $O(k)$ flags/identities and a
preorder on $O(k)$ visible tokens; local pairings are a
partial matching of $O(k)$ slots. There are
$2^{O(k\log(k+2))}$ choices for all such objects as well
as for gluing two states and interleaving their visible
preorders. Rectangle checks and extrema manipulations are
polynomial in $k$. The counting polynomial has degree at
most $n$ and all intermediate integers have polynomial
bit length (bounded by the number of partial subsets
times the number of weak rank orders extending fixed pins).
Hence summing over term nodes has the stated complexity.

For a supplied undirected Hasse expression, apply the
directed-$4k$ constructive conversion: within any undirected
outside-neighborhood label, its cut forms a complete bipartite
graph to its common neighborhood. Its Hasse orientation
admits at most two directional outside profiles because a
directed three-edge path with adjacent endpoints is
impossible. The original binary cut tree can therefore be
relabelled by at most $2k$ exact directional profiles per
cut; use disjoint child palettes of size $2k$ for cross
arc construction. One occupied label from each parent
profile's preimage is its merge representative; name
permutations of recursively built child syntax ensure
the two palettes are disjoint without using more than
$4k$ names. See the separate Hasse-orientation proof.
This changes neither the supplied-parameter asymptotics
nor the meaning of covers.

## ETH lower bound with an explicitly supplied linear expression

Use Bonamy, Kowalik, Nederlof, Pilipczuk, Socała, and Wrochna,
[*On Directed Feedback Vertex Set Parameterized by Treewidth*](https://arxiv.org/pdf/1707.01470),
arXiv v2, §6, Theorem 16, Lemmas 17–18, and the construction
in the proof of Theorem 2. Write $q$ for the size parameter
of their thin $q\times q$ Hitting Set, where the source lower
bound excludes $2^{o(q\log q)}$ times a polynomial in input size.

The width claim here concerns those explicit hard DFVS
instances, not arbitrary DFVS instances of bounded treewidth.
Their first permutation formula has a common core of
$2q+1$ indices and clauses of length at most $q$. In the
third-to-second constraint transformation of Lemma 18,
each original clause $C$ uses at most $2q+2$ fresh local
auxiliary indices, at most $2q$ ternary clauses, and two
unit clauses, with no auxiliary index shared across distinct
$C$. Use distinct fresh indices for all clauses; the total
number allocated remains polynomial. Turning ternary
clauses into the proof's OR-gadgets adds six nonterminal
vertices per ternary clause; unit clauses add an arc and
no new vertex. Hence in the final digraph every local
vertex or gadget edge is supported in one group belonging
to $C$, apart from its shared core endpoints. Make a path
decomposition by one bag per original clause, in arbitrary
linear order, containing the full common core and all
its local auxiliary vertices and OR-gadget vertices.
Every noncore vertex occurs in just its own bag, every
core vertex occurs in all, and every arc has both endpoints
in a bag. Each bag has size $O(q)$ (for example at most
$(2q+1)+(2q+2)+12q$). Repeated directed arcs may be
deduplicated without changing DFVS.

For every source vertex $v$ use a diagonal cover $L_v<R_v$;
for every source arc $u\to v$ use the private six-cycle
$L_u-C_a-A_a-D_a-B_a-R_v-L_u$ oriented from all left to all
right endpoints. This is the direct unweighted height-two
reduction: no group cycle contributes more than two bumps
(any three matching edges alternate around its cycle), and
selected diagonals induce an acyclic source subset. Conversely
take a maximum induced acyclic source subset and pair the
two private edges of each arc gadget; after those contractions,
each source arc is a direct precedence plus a parallel
two-subdivision, which does not create a new cycle. Thus
maximum bumps are $2|A(D)|+|V(D)|-\operatorname{dfvs}(D)$.
For the full argument and prior scope see the separate C6
proof; a matching ETH lower also follows from
Philip–Vågset, [*ETH-Tight Complexity of Optimal Morse
Matching*](https://arxiv.org/html/2603.05406v1), §5, but
the path-decomposition transfer here is explicit.

In the source paths of bags duplicate each original label
into $L_v,R_v$. For each arc gadget choose a corresponding
source bag and **insert** adjacent to it on the path a copy
of the full doubled bag plus the gadget's four private
vertices. If several arcs use that bag, insert one such
copy for each. This keeps a path decomposition, preserves
all occurrence intervals, and increases its width by at
most an additive four after duplication. The resulting
height-two Hasse graph has a constructible path
decomposition of width $O(q)$.

A directed graph of given path-decomposition width $w$
has a constructible linear $(w+2)$-expression: process
a nice path from left to right, maintain a unique singleton
label for each currently active bag vertex, and reserve
one dead label for vertices that have been forgotten.
On introducing a vertex, all earlier neighbors are still
in the bag, since every edge's two vertex intervals overlap;
add exactly its arcs in their proper directions using
the singleton labels. On forget relabel it to the unused-in-
joins dead label. At most $w+1$ active labels are needed
at any time. Only singleton unions are used. Ignoring arc
directions gives the corresponding supplied undirected
expression at the same width. Thus the complete reduction
maps thin parameter $q$ to supplied width $O(q)$ in
polynomial time and proves the claimed ETH lower.

## Checks and scope

The reference extrema DP implements signed cardinality histograms on directed Hasse cut profiles and matches literal extension/bump-subset enumeration on 88 inputs, including random relabelled cuts, sparse degrees and actual ties. This is separate from the directed-expression reconstruction replay. Lean checks the finite complete-rectangle extrema equivalence, union updates, and the marked singleton variant, not the full finite-state program or complexity result.

The [bipartite weighted lower bound](https://github.com/derekblair/math-proofs/pull/198) transfers from uniquely restricted matching to height-two optimization with arbitrary binary weights on bumps, since all comparabilities are covers. This does not affect the unweighted bound above.
