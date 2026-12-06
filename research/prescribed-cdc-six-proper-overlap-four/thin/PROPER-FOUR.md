# Robust six-mark tree quotients: proper four-shared cuts with a thin endpoint

For each mark take the minimal subtree of the original tree meeting all
its tagged leaves. At a proper cut (an exclusive mark on each shore)
with four shared marks and exactly six total, let w and z be its
exclusive marks. The connecting path between the disjoint w and z
subtrees has endpoints at their respective branch vertices (each mark
is represented by at least four leaves from robustness; those subtrees
cannot be single leaves). Both branches toward its own exclusive
subtree contain its exclusive mark. Every such branch on the w side
uses only the five marks comprising w and the four shared marks.

Fix stem color A in a rooted half and use exact normalized profiles:
the coordinates are p even, v odd, and normalized load is p·B+v·A.
A four-shared endpoint profile is the projection of the corresponding
raw five-mark profile after requiring load zero at its exclusive w.
Every shared label is present in the raw endpoint side of a
proper-four path, provided the global quotients considered do not
already have a proper cut with ≤3 shared labels (which is a separate
known solved branch). To see this, each edge of the path's two exclusive
subtree connector is proper, hence every other mark must occur on both
sides of each such edge, in particular at the respective endpoints.

If the global tree has no flow, its endpoint slice may not be empty
unless actual robustness already fails: merge any two of the four
shared labels, apply the already checked robust ordinary five-mark
theorem, and unzip the coloring without balancing the merged two
labels individually. Exclusive w is not merged and must balance, so
the raw half has a point in the w-zero slice. A pure-pair translation
period in any raw rooted subtree also suffices to finish: merge that
pair in the real quotient, then adjust that subtree by the difference
required across the pair. An analogous period in a conditioned slice
works for its visible shared pair; same merged-flow argument. These
are pruning rules for a putative robust six-mark counterexample.

## Finite endpoint catalogue when its projection is thin

A complete H row and a full V column are defined over all corresponding
profile coordinates. A half is thin if neither occurs; otherwise rich.
On five raw marks, a rich raw parent with two thin children is called
a birth. A fork with two rich children is full. A fork with one rich
child always inherits an H row; if the child already had H, the fork
also has V. These are direct applications of the normalized fork map
(p,v),(q,b) -> (v+q+b,p+b), together with its tau image.

At the endpoint of the exclusive subtree both children contain w.
If both raw children are thin, use their complete ordinary five-mark
thin catalogue. If one child is rich with an H row anchored v=h, then
some point (q,b) of the other child gives a rich conditioned slice:
its V column is guaranteed when h_w+q_w+b_w=0, or its H row when
h_w=q_w. In particular, if a w-load is A then (q_w,b_w)=(0,1);
if w-load is either nonstem color, tau gives both (1,0) and (1,1).
At least one of the equalities holds, irrespective of h_w.
If the rich child is V-only, it must have been a birth. Its raw V
column p gives a conditioned H line if p_w=b_w. If that fails for
all other points, b_w is constant; tau-invariance forces q_w=0.
The other child is then monochromatic w: by the exact affine hull
formula, for any supported w and any other supported label j there
is a vertical direction e_w+e_j, contradicting constant b_w.
Thus the only additional origin of a THIN endpoint is V-only
birth plus monochromatic w.

Use clipped terminal cuts at four, with the parent edge midpoint
explicitly on side 0. Each complementary pair is bounded by a
Pareto frontier; use independent frontiers across masks, which can
overestimate but cannot delete actual possible upper vectors.
The conservative fork formula is
c(M)=min(4,c1(M)+c2(M),1+c1(M^c)+c2(M^c)).
At the conditioned endpoint, the four-visible cut controls arise
by minimizing over both choices of side of w; apply the minimum
componentwise to paired upper values. Global robustness requires
the own-side endpoint cost to separate w from all other labels to
reach four. Its counterpart half cannot add cost for this assignment.

A four-mark rooted cap whose profile is a subset of a conditioned
endpoint and whose cut vector dominates the endpoint's upper controls
may replace it. The resulting five-mark quotient is still robust,
and its ordinary flow lifts by the local profile subset. The four
cap book consists of genuine rooted color/cut representatives: its
format is explicitly the exact rooted four-mark catalogue, not a
coordinatewise inflated five-mark envelope.

## One-special tagged closure for the remainder

Replace the w-only balanced endpoint by a *formal* tagged leaf with
its conditional four-shared profile and conservative cut costs; z
and the four visible shared marks remain. No physical leaf is
being asserted for that atom. The atom is thin in the five-visible
space (z absent). Along any remaining rooted component, at most
one tagged atom can occur. Ordinary profiles use the complete
already audited 3796 thin and 48011 birth orbits. Compute the
ordinary+special thin closure and also collect its first rich births.
Zero-flow disjoint matching at a cut implies no full profile or
pure-pair period. For a visible pair period, apply robustness and
the ordinary five-mark theorem to the REAL six-mark quotient with
those visible two merged, leaving w individually balanced. This
projects back to the formal leaf; adjust by the period to obtain all
zero balances. Thus the pruning remains sound in the tagged model.

Any counterexample has an edge where both sides are thin or first
rich births. If a half has inherited richness, its H row requires
the opposite half to be thin. Descend to its rich child across the
intervening fork. If that new opposite half is also rich then both
halves must be V-only (an H meets any rich profile), hence both are
first rich births. Otherwise keep descending until the first rich
birth. This terminates on the finite tree, and the formal special
atom itself is thin. Thus every final edge enumerated has the stated
shape, whether determined by descent or the initial split.
The exact terminal comparison is exhaustive over the two possible
tags of the rich side, all relative mark permutations, disjoint
sets, and all complementary cut frontiers. The reproducible run
has 3759 tagged thin profiles and 43568 tagged births; 1203080655
joins; 756949845 disjoint terminal comparisons; only two are
cut-feasible, both a rich birth of size >128 opposite a thin
profile of size <=8. The code's optional relative-merge screen
does not remove either of those two; it is redundant here.

At a permitted terminal split, the rich birth is the fork of two
thin arms. Re-root at either of their stems in the remaining
tree with its one formal atom (the junction is outside the atom).
The other side must be a surviving first birth (or still thin);
in either case the exact terminal signature forces that original
thin arm to have size <=8. Indeed a thin-thin obstruction is
absent and the only surviving signatures have tiny thin side.
All three arms now have size <=8, yet a two-arm fork contains
at most 2*8*8=128 points, contradictory to the original birth.

This settles any such proper-overlap-four configuration with at least
one thin conditioned endpoint. If both endpoint profiles are rich and
the connecting path has at least two edges, join the endpoint to the
first intervening side branch. Over the four shared coordinates this
gives inherited H; it then stays H at every subsequent fork, matches
the other rich endpoint, and lifts. The case of a ONE-edge connector
with two V-only conditioned endpoints requires the separate
enumeration described in MONO.md; this file does not claim it is
settled. A general no-proper-cut (Helly) six-mark configuration remains
outside this packet.
