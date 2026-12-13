# A 683-edge eight-cube candidate needs at least four empty squares

An empty square has no retained edge. An opposite square has exactly
two retained edges and they are opposite (in one occupied direction).
For any square-free 683-edge subgraph of Q8, the number of empty
squares is at least four. This is a restriction, not an exclusion
of all 683-edge candidates and not Lean-checked.

## The square moment

Let z count empty squares and o count opposite squares. In a
square with k retained edges, the number of adjacent edge pairs
is k−1, except an empty square adds one and an opposite square
subtracts one. Sum over squares; there are 1,792 squares and each
edge lies in seven of them. Every incident pair of edges in the
cube belongs to exactly one square, hence

    z−o = Σ_v binom(d(v),2) − 7·683 + 1792
        = 1 + Σ_v [(d(v)−5)(d(v)−6)/2].

Write e for the last sum, a nonnegative integer. If z≤3, then
e≤2 since o≥0. In particular all vertices have degrees in {4,5,6,7},
at most e of them have degree four, and a degree-seven vertex
cannot lie on an empty square (it misses only one direction).

## Attaching to an empty square

Fix an empty square F. Its four vertices each miss both directions
of F. The six external directions provide a full attachment when
all four corresponding external edges from F are retained. If F
contains f degree-four vertices, there are at most 4+f missing
external edges at its vertices, hence at least 2−f full attachment
directions. For each full direction d, the translated square is
not full; choose a missing edge in that translate. Its counterpart
in F is also missing. The square joining these two missing edges
has both d-connectors retained and is an opposite square. It
shares a missing edge with F and d is external to F. Call it a
witness. Full attachment directions give distinct witnesses with
distinct occupied directions.

For any fixed opposite square with occupied direction d and
missing direction i, its two missing edges are in distinct
d-levels. When it witnesses F, F lies in one d-level and
contains whichever of those two edges lies in that level.

## Exclude z ≤ 3

There is at least one empty square by z−o=1+e. If z≤2 and e=0,
there is at most one opposite square but any empty square needs
two witnesses. If z≤2 and e=1, there is no opposite square but
an empty square has at most one degree-four vertex and needs at
least one witness. Other values of e are impossible when z≤2.

Now suppose z=3.

* **e=0, o=2.** Each empty square needs both opposite squares as
  witnesses. Their occupied directions d and d' are distinct,
  external to every such square. The second opposite square is
  constant in direction d (its occupied and missing directions
  are both different from d), so it fixes which one of the first
  opposite square's missing edges belongs to each of the three
  empty squares. Symmetrically the second missing edge is also
  fixed. If these two fixed edges are distinct, at most one
  coordinate square contains them both. Otherwise all three
  empty squares contain the same edge in direction i. Each
  endpoint has degree five and already misses i, so each has
  only two other missing directions. At most two empty squares
  can contain that edge.
* **e=1, o=1.** Each empty square must contain the only possible
  degree-four vertex v; otherwise it needs two witnesses.
  The one opposite square has occupied direction d, external
  to all empty squares, so v fixes their d-level and therefore
  their common missing i-edge. A square containing that edge and
  v is unique if v is outside the edge. If v is on the edge,
  its other endpoint has degree five and can supply at most two
  other missing directions, again allowing at most two empties.
* **e=2, o=0.** Every empty square must contain both degree-four
  vertices; otherwise it needs a witness. If the two vertices
  are nonadjacent there is at most one coordinate square
  containing them both. Otherwise two distinct empties share
  their joining edge, with distinct second directions j and j'.
  In the first empty square, the external direction j' is
  missing at both degree-four vertices. There are at most six
  missing external edges at the four vertices, so this repeated
  direction leaves at least one of the six directions with a
  full attachment. That would give an opposite square.

All cases contradict z≤3.

## Further rooted necessary condition

For any empty square of a candidate whose four root degrees and
24 first-shell degrees all lie in {5,6}, let h be the number of
degree-five root vertices. Let Q be the sum, over the six
translated root squares, of 3 minus their edge counts. For each
root vertex v put k_v=d(v), since both of its root edges are absent.
Count its shell-1 to shell-2 edges, in the six external coordinate
directions, and call the count f_v. Of the 15 unordered direction
pairs, each contributes at most two such edges, and each pair whose
two root attachments are present contributes at most one. Thus
B=Σ_v [30−binom(k_v,2)−f_v]≥0. Counting degrees on the first shell
gives the exact budget

    (#degree-six first-shell vertices) + B + 2Q = 4h.

In particular when all root vertices have degree six, all first-shell
vertices have degree five, every translated root square has exactly
three edges, and every external direction pair at every root vertex
uses exactly one horn edge. This identity does not assume that
the other root squares are nonempty and is not a complete local
characterization.
