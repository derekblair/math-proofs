# Four empty squares are not enough at 683 edges

This strengthens [the four-empty-square requirement](EMPTY4.md).
A square-free graph on Q8 with 683 edges must have **at least
five completely empty coordinate squares**. The unrestricted
existence question is still open; this is not Lean-verified.

Use the notation z,o,e from EMPTY4.md: z is the number of empty
squares, o the number of exactly-two-opposite-retained squares, and
z−o=1+e where e is the total degree penalty
Σ_v (d(v)−5)(d(v)−6)/2. Suppose for contradiction z=4, so
e∈{0,1,2,3} and o=3−e.

An opposite witness of an empty square F is obtained from a full
external attachment as in EMPTY4.md. In particular its occupied
direction is external to F and it shares a missing edge with F;
opposite witnesses from different full attachment directions
are distinct. In the arguments below we always count these
witnesses, not other opposite squares that merely touch F.

## Repeated directions and shared witnesses

For F, let u be the sum at its vertices of 5−d(v). Its total
number of missing external edges is exactly 4+u (each root vertex
misses both internal directions). Thus it has at least 2−u full
attachments. If F shares an edge g with another empty square,
the second direction of that other square is an external direction
missing at both endpoints of g in F, so this external direction
is counted twice. In this case there are at least **3−u** full
attachments. If three distinct empty squares share g, there are
two such repeated external directions at each of the three roots,
and hence at least **4−u** full attachments.

Two opposite witnesses with distinct occupied directions, shared
by two or more empty squares, must have a common missing edge g
and all of those empty squares contain g. Indeed each occupied
direction is external to every attached empty root, and the other
witness's missing edges are both fixed in that direction. This
forces one choice of missing edge from each witness, independent
of the empty root. Distinct edges can determine at most one
coordinate square. A related one-witness observation: all empty
squares sharing a fixed vertex v and having the same opposite
witness O contain the same missing edge of O, since v fixes the
level in the occupied direction. If any two of those empty squares
are distinct, v lies on that common edge.

## Cases

* **e=0, o=3.** All degrees are five or six, and each empty square
  has at least two witnesses. Choose a pair of its witnesses (with
  distinct occupied directions) for every root. Since there are
  only three pairs, a pair is chosen twice. The two empty squares
  then share an edge; by the repeated-direction bound each needs
  all three witnesses. Any proposed third empty square chooses
  some pair of these three, a pair shared with both original
  empty squares, so it must contain their common edge. Its
  endpoints have degree at least five and already miss the
  edge direction, leaving at most two common other missing
  directions. At most two empty squares contain the edge.

* **e=1, o=2.** There is at most one degree-four vertex v. Any
  empty square without v has both opposite witnesses. If two
  such roots existed they would share an edge and therefore
  need at least three witnesses. Thus at least three empties
  contain v, and each needs at least one witness. Two of them
  share an opposite witness; they share its same missing edge g
  incident to v. With u≤1, the repeated-direction bound forces
  both witnesses at each of these two roots. Any third root
  containing v has a witness in common with them, and so
  contains their common edge g. The other endpoint of g has
  degree at least five, which allows at most two empty squares
  using g. This is a contradiction.

* **e=2, o=1.** Only degree-four vertices can contribute positive
  deficit 5−d, and there are at most two of them. Every empty
  has at least one degree-four vertex. If an empty has exactly
  one, it needs the sole witness O. For each specified degree-four
  vertex v there is at most one such empty: otherwise two share
  O and v, hence share an edge, and would need two witnesses.
  If there are not two degree-four vertices this already fails.
  With two degree-four vertices, an empty containing both is
  unique when they are nonadjacent. If they are adjacent,
  three empties containing both would share their joining edge,
  and two repeated directions give at least two witnesses at
  each. Hence there are at most two empties containing both.
  Four empties would require exactly two containing both and
  one containing each in isolation. The two double-containing
  empties have a shared edge, so each needs O. In each of the
  two single-containing empties, its specified degree-four
  vertex fixes the level in O's occupied direction, and hence
  forces the same missing edge of O as the double-containing
  empties. That edge joins the two degree-four vertices, a
  contradiction to containing just one.

* **e=3, o=0.** If a degree-three vertex v uses all the penalty,
  every empty must contain v to supply deficit two. No two
  such empties share an edge, by the repeated-direction bound.
  Their two root directions must be disjoint pairs of the
  five missing directions at v, allowing at most two empties.
  Otherwise all degrees are four through seven and at most
  three vertices have degree four. Every empty must contain
  at least two of these vertices because it needs u≥2.
  Two distinct empty squares cannot share a pair of degree-four
  vertices if one has exactly two: the shared pair must be
  adjacent (otherwise it determines the square), and sharing
  their joining edge forces at least one full attachment for
  the empty containing exactly two. Two distinct empties
  containing all three are also impossible, as three common
  vertices determine a coordinate square. Thus each of the
  at most three pairs of degree-four vertices appears in at
  most one empty square, so there cannot be four empties.

All possibilities are excluded. Nothing here excludes five or
more empty squares.
