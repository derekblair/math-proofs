# Projective octagon pseudoforests allowing octagon–heptagon edges

Let G be a finite simple connected cubic graph polyhedrally and
cellularly embedded in the real projective plane, with face sizes
5, 6, 7, 8. Mark an arbitrary subset of its vertices and replace
each by a triangle with distinct original attachments. Suppose
the octagon adjacency graph is a triangle-free pseudoforest, and
that the unique cycle of any cyclic component is essential in
the dual embedding. Impose only this additional marking restriction:

> A singly marked octagon whose marked vertex lies on two
> pentagons does not share an edge with an unmarked heptagon.

**Theorem.** The resulting graph has a simple 8-, 16-, or 32-cycle.
In particular, all octagon–heptagon adjacency is permitted if
no marked vertex lies on two pentagons (including the case of
pairwise nonadjacent pentagons and arbitrary marks), or if no
octagon has exactly one mark. The family includes octagon
forests, and allows arbitrary heptagon adjacency.

## Pinned premises

1. [Unrestricted local palette](../palette/PROOF.md), `Peter-EG-RP2-Max8-Unrestricted-Palette.tar.gz`, SHA256
   `61b43cebc17ec3aa65024a3ed86fc870eadbb8cd2a38120e70654875742f5112`:
   P4,P5,H3 are impossible without restrictions on face adjacency
   or marking. Here P/H/B/O denote lengths 5/6/7/8, and a subscript
   is the number of marks.
2. [All orientations of the B2 neighborhood](../no-b2/PROOF.md), `Peter-EG-RP2-Max8-No-B2.tar.gz`, SHA256
   `2b686c595cd7912fe70fd79b7a5be207170eba9f89127a6391c66ec9931655bd`:
   B2 is impossible under the same hypotheses. This uses the previous
   reduction and exact enumeration with arbitrary B4/O3 neighbors.
3. [Essential pseudoforest](../../eg-projective-marked-octagon-essential-pseudoforest/PROOF.md), `Peter-EG-RP2-Marked-Octagon-Essential-Pseudoforest.tar.gz`, SHA256
   `cbb77a15f996e46ab57d438bc16abee75507c49b17fc6f65dad1fe906e2dc82d`:
   the disk-gluing and two-color transition proof. The earlier theorem
   assumed no octagon–heptagon edges; the precise substitutions
   below remove that premise.
4. [All 5–7 truncations](../../eg-projective-all-567-partial-truncations/PROOF.md), `Peter-EG-RP2-All-Partial-Truncations-567.tar.gz`, SHA256
   `02481e0e0e328acf933f54822dc689b5f8a9d97b40e527c5f9d0ff6037f5d7fd`:
   closes the case of no octagons.

## Color substitution and scope audit

In hypothetical avoidance the first two items leave only
P0,P1,H0,H4,B0,B3,B4,O1,O2,O3. Define low nonoctagonal
types to be P0,P1,H0,B0 and high nonoctagonal types to be
H4,B3,B4. The exact pair table forbids all low–high edges.
As before, at each octagon no two octagonal seats are
consecutive because the octagon graph is triangle-free.
All octagon edges therefore have two nonoctagonal third
faces at their endpoints. They are distinct because one
face serving at both endpoints would share two separate
edges with the same octagon (contrary to polyhedrality).

Apply the two-color transition argument from item 3 to these
enlarged color classes. It uses only the low–high separation
and triangular face incidences. Transition edges (one low and
one high endpoint third face) form an even-degree subgraph,
since they count color switches in the reduced cyclic link
of each octagon. A nonempty component of transitions must
be the unique cycle of its enclosing octagonal component.
At each cycle vertex the two arcs between transition edges
have constant opposite colors. The two incident triangular
facets of a cycle edge identify its same-colored flank at
both ends; the color cannot swap while following that edge.
Thus the cycle has a two-sided tubular neighborhood, contrary
to its supposed essentiality in the projective plane.
Every octagonal component is consequently uniform, meaning
all its nonoctagonal neighbors share the same color.

For low components, O3 is impossible directly: no low type
can meet it in the pair table. An O2 with low nonoctagonal
neighbors may see only P0 or P1 among them, not B0 or H0.
As in item 3, the two marks are nonconsecutive (no low or
O1/O2 contact accepts a double-marked edge). At least three
of its four ordinary edges go to octagons: otherwise two
P0 neighbors, independent because P0–P0 produces an unmarked
8, give a disk boundary with d=14,m=2 and lift16. Thus every
low O2 has octagon degree at least three.

For a low O1 its mixed neighbors can only be P1; the other
potential contact types B4 and O3 do not belong to the low
component, while O1–O2 is ordinary and O1–O1 inadmissible.
The unique marked corner therefore lies on two P1 as in
item 3. By the additional restriction this particular
octagon cannot meet B0. Its entire nonoctagonal link thus
lies in P0,P1,H0 exactly as in the proof in item 3.
Accordingly that exact same disk/slot proof excludes octagon
degree zero or one: extra P neighbors use two slots at
the marked P1 pair each, extra H0 at least one, and a single
O2 partner would have two distinct extra low pentagonal
neighbors at its ends. Every low O1 has octagon degree ≥2.

If the pseudoforest has any low component, its min degree≥2
forces it to be a cycle (all degrees are two); such a
component contains only O1, impossible by the pair table.
Thus all octagonal components are high. High nonoctagonal
types cannot meet low types, and neither can high octagonal
components. There are pentagons by Euler, so connectivity
excludes all high types; in particular there is no octagon.
Item 4 supplies the contradiction.

This allows high octagons adjacent to marked heptagons and
does not assume any global absence of octagon–heptagon
contact. The theorem is a strict extension of item 3 under
a localized marking condition, not a solution of the
unrestricted 5–8 case. The finite arithmetic and the prior
patch checks are exact; the topological proofs are not Lean.
No priority is asserted.

## Reproduce the dependency chain

Check the repository packet with `sha256sum -c SOURCE.sha256` from its root, then run each stage in its own fresh copy (some generators rebuild fixtures). The archived checksums above identify the independent source packets; the linked proofs are the repository copies.

* Item 1: run `python3 -u check.py`, `python3 -u regions.py`,
  and `python3 -u patch.py` in order; together their output matches
  `REPLAY.log`. The first checks the full pair palette and H3
  arithmetic, the latter two rebuild and exhaust the P5 wheel.
  The P1 wheel and B2 all-P1 subcases link to the 5/6/7
  local archive cited in that stage.
* Item 2: run `bash check.sh`; this builds the C++17 check,
  reproduces 19,818,920 mark assignments with no exception, and
  matches `REPLAY.log`. Run `bash check.sh --python` optionally
  to duplicate the cycle and coloring check in Python.
* Item 3 and this packet: `python3 check.py` independently
  reproduces each packet's `REPLAY.log`. Item 3 is used for its
  written topological transition and small disk/slot proof with
  the substitutions checked above, not to assert its old hypothesis.
* Item 4: `bash check.sh` runs its finite check; the accompanying
  proof links its own explicitly scoped 5/6/7 local prerequisites.

Pentagon independence was not used in the general argument. It
is solely a corollary condition which makes the pointwise marking
restriction vacuous: at a cubic vertex two incident pentagons
would necessarily share an edge.
