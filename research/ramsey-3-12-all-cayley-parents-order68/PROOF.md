# All order-68 Cayley parents fail to yield a 53-vertex (3,12)-witness

Every induced 53-vertex subgraph of a triangle-free Cayley graph of order
68 has independence number at least 12. This packet covers the
nonabelian groups and depends on the two [cold-replayable abelian packets](../ramsey-3-12-cyclic-through69-and-abelian68/README.md):

- Cyclic parents 53–69: Peter-Ramsey-3-12-Cyclic-Puncture-53-69.tar.gz,
  SHA256 d45fc1b9d1d149e97138d7f91d713baf18b3280438e279aeddef2d487db87555.
- Noncyclic abelian order68: Peter-Ramsey-3-12-Abelian-Order68.tar.gz,
  SHA256 5329c368e58a1eb549af0e159985e47f1395c604fdb345c7bd6c602eafee3f26.

This is not an exclusion of all vertex-transitive order-68 graphs,
not an improvement of the general R(3,12) interval, and not Lean.

## Groups and parent filters

By Sylow, the subgroup of order 17 is unique and normal. Any Sylow
2 subgroup of order four has trivial intersection with it and their
product is the whole group. Thus the possibilities are semidirect
products of C17 by C4 or C2². The automorphism group of C17 is
cyclic of order 16. For cyclic quotient, the action's image can be
trivial, order two (multiply by −1), or order four (multiply by 4;
13 is the inverse choice of quotient generator). For Klein quotient,
the image is trivial or its unique order-two subgroup (all choices
are equivalent up to renaming a quotient basis). The latter group
is D34×C2, with D34 of order 34. This lists the two abelian and three
nonabelian cases, with the subsequent computations independent of
whether any further cross-action identification happens.

Vertices have labels 4a+h. Multiplication uses
(a,h)·(b,k)=(a+action(h)b,hk). A symmetric connection set gives
undirected adjacency from x to xS and left translations are
automorphisms. As in the abelian packets one may enlarge to
maximal triangle-free symmetric connection sets. A witness would
delete only 15 vertices. The degree cut 53(d−11)≤15d gives d≤15;
an independent set of size 15 in the parent is fatal by translation
averaging (mean retained 15·53/68>11).

## Exhaustion and isomorph verification

A triangle can be translated to 1,x,y. Its three inverse classes give
a forbidden singleton, pair or triple (use the class of x⁻¹y).
The primary enumerators exhaust all such masks in an ordered
subset recursion, discarding candidates violating those constraints
or degree cap and testing maximality against additions of every
available class, even if an addition itself would exceed the cap.
The second enumerators use full adjacency rows: a triangle at 1
is exactly a nonempty intersection of row R with xR for some x∈R.
The Klein direct checker only tests the newly appended inverse
class when extending, because the preceding row is triangle-free;
one representative suffices since R∩xR is nonempty iff
R∩x⁻¹R is nonempty, by left multiplication by x⁻¹.
It also independently changes candidate order and uses binary
include/exclude independence search.

For D34×C2, both searches put the subgroup of trivial action first.
Before choosing the first outside inverse class they rule out an
independent 15-set within this subgroup, which no later outside
edge can affect. Translation within the subgroup justifies anchoring
that independence check at identity. This side condition is
necessary, so the optimized search is exhaustive for any witness.

The paired enumerators agree on the same literal masks:
- Inversion action by C4, 272 raw, 2 automorphism representatives.
- Order-four action by C4, 544 raw, 3 representatives.
- Inversion action by C2², 10,064 raw, 25 representatives.

For the cyclic quotient we quotient by the maps r↦r^u and
s↦r^v s^e, u nonzero modulo17, v arbitrary, e=1 or 3 in the
inverting case, e=1 in the order-four case. They preserve action
and group relations: the geometric sum of powers of the nontrivial
action is zero, so the new quotient generator satisfies its order
four relation. Their quotient map and their restriction to C17
are invertible, so these are automorphisms. For the Klein case use
r↦r^u, s↦r^v s or r^v sz for the inverting involution s, and
fix the central involution z. These likewise preserve all relations.
Only these explicit automorphisms are needed; larger isomorphism
groups would not affect correctness.

The two inversion-by-C4 reps and twelve Klein reps have literal
isomorphisms to cyclic or noncyclic abelian parents already
covered in the pinned packets. The checker tests their full
68-vertex adjacency correspondence. The other 16 reps (three
and thirteen respectively) use the following standalone searches.

## Exact overlap cutoff

For each listed rep and every supplied literal independent 14-set W,
the code checks independence and size, then includes the full left
translation orbit with multiplicity (68 shifted windows).
A valid deletion set D has |D∩gW|≥3 for each shift, and
sum_g |D∩gW|=15·14. The excess above 3 therefore totals 6 per
orbit, and the sum of positive parts for any partial deleted set
is already a monotone lower bound of that excess. Every retained
vertex must lose at least d−11 neighbors, where d is derived from
the actual row. Exhaustive integer propagation and first-selected
branch partition are identical to the cyclic packet. The lexical
normalization prunes only irrevocable comparisons to other left
translates. Each group acts freely transitively on vertices, so
each canonical final indicator begins with a deleted identity.
Each individual invocation exits with failure if its finite cap
is crossed or if a possible cut survives. All 16 exit without
either event. Nothing requires solving a general SAT instance.

Cold replay: `sha256sum -c SOURCE.sha256 && sh replay.sh`.
The two literal Klein inventories are the expensive step.
