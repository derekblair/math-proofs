# Transfer-state automata: a conditional 482-vertex kernel

Use the same exact physical reduction and the same admissible
six-label transfer rewrites as in the earlier 828-vertex packet:
maximum candidate word length six, preserving an ordered sequence
of at most three protected labels on each replaced block, with the
new transfer relation contained in the old relation in every hue
and all six loads. From the earlier canonical four-cut partition
bound, the protected caps B for m=2,...,10 mixed cherries are
70,60,55,50,40,31,25,20,19 respectively.

Rather than partitioning each shaft into disjoint short intervals,
we retain *every* eligible overlapping suffix condition. An
automaton state is the suffix after the fourth-most-recent
protected vertex, or the entire prefix when there is no fourth
protected vertex. Store its letters, normalized by order of
first appearance, and every protected position. To append a
letter, choose any known label or the next fresh label if fewer
than six currently appear. A previously dropped label is
indistinguishable from any other absent label for these local
tests. If a fourth protected vertex enters the active window,
erase through the oldest protected vertex and normalize again.
A block starting before the active suffix then has at least
four protected vertices and is outside this restricted rule
system. Blocks that end earlier were tested already. Test all
suffixes of length at least two for a valid shortening and
keep the transition exactly when none is eligible. A
one-letter block cannot be shortened to empty because its
boundary hues differ.

This state representation accepts every actual shaft with no
eligible shortening, with an edge per actual position, and
weight one protected count only on protected transitions.
The state word itself has at most three protected vertices
and is irreducible, so the prior exact census guarantees a
finite state set (maximum active length thirteen). To compute
the maximum accepted length A(p) for exactly p protected
positions, propagate longest lengths across unprotected edges,
which always increase active suffix length, then cross a
protected edge to the next protected-count layer. Initial state
is the empty word. The independent audit uses iterative
free-edge relaxation instead of sorting by suffix length.
It also computes transfer via layer-by-layer set propagation
and indexes candidates by protected subsequences, instead of
the literal DFS walk bitsets and direct subsequence filter
used by the primary. The two state constructions agree on
279,375 reachable states, 1,397,635 labelled transitions and
the entire table A(0) through A(70).

Lean and the arithmetic replay check 25 A(p) ≤ 225+82p for
all p in this table. Summing over s=2m−3 shafts with at most
B protected positions gives at most floor((225s+82B)/25) shaft
vertices. Add 2m−2 junctions, double and add two to account for
the full physical cubic tree. The worst over the nine cases is
**482 vertices**, only from m=2. The exact max convolution of
the recorded A table in combine.py also gives 482 at worst;
it tightens several other rows, giving at most 468 physical
vertices for m≥3. This is a conditional upper bound, not a
search of all such trees or a proof that any counterexample
exists.

Run `LEAN=/path/to/lean bash replay.sh`. The two external exact
C++ checks may take several minutes each. Ordinary Lean
certifies the table envelope and final count, not the
automaton or the physical graph theorem end to end.
