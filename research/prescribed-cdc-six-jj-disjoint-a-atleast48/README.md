# Disjoint four-thin J/J: all selected isolated A rows of size at least 48

This closes the complete size-at-least-48 subclass in the disjoint
omission case. It does not settle the whole disjoint case or the
six-mark graph conjecture. The only isolated A row cardinalities in
the separately completed catalogue below 48 are 16, 30 and 31.
The bound is on the **selected lower A** after the pinned dominance
map, not the size of any arbitrary original rooted arm profile.

The four old thin arms omit physical marks 0, 1, 2, 3, respectively.
As in the fixed A130 calculation, any remaining failure needs the
four opposite pairs nondominated in the actual paired five-leaf
sense. The affine-support matching lemma allows normalizing one
isolated role to A: both A--C and A--D relations also fail the
specified valid affine-line gate. Call those two role domains hard.
The source generates the exact ordered lower profiles and pair
ownership; it does not assume any large input condition beyond those
previously proved dependencies.

At fixed omitted labels, swapping 2/3 together with arms C,D, and
independently swapping the common labels 4/5, preserve the diagram and
all constraints. Apply the three nonidentity permutations to select
a canonical isolated A. There are 4,203 such A rows of size at least
48, with 183 having an empty hard domain. At every other A enumerate
the complete Cartesian product of both hard neighbor lists. B is not
individually enumerated per such triple: first compute the exact inverse.

## Exact inverse and exclusion

In the left inverse-L chart the full right endpoint is
Q = (C xor sigma D) union (sigma C xor D), and the ordinary left is
A xor sigma B. Here sigma fixes the old middle palette color and
swaps the other two nonzero colors as in the independent palette
lemma. For each a, take the slice of Q with mark 1 equal to a[1].
Remove this coordinate (B omits it) and XOR the remaining loads by
a. The final load coordinate is determined by parity. The union
is the exact set of matchable sigma-B loads in all 256 possibilities.

If there are more than 240 matchable loads then any B contains a
match: every lower profile has at least 16 distinct loads, and the
complement is smaller than 16. This size property, tau invariance
and occurrence of both nonstem loads at every supported mark are
each separately verified on all 17,595 literal lower profiles.
Otherwise undo sigma, union with the tau image (a real B is tau
closed) and check the remaining complement by cardinality, support,
or directly checking for a lower B bitmap contained in it among
exactly the necessary nondominated C--B and D--B choices. This final
test uses nondominance but **no cut caps**.

Of 144,226,841 triples, 144,162,111 give all 256 loads and 51,178
further triples give more than 240. The remaining 13,552 triples
all exclude a true B under the exact final test. The independent
direct physical 1024-position fork formula is checked against
every B code at every nonfull inverse, as well as the first pair
of every nonempty representative A row. No unresolved case.

## Projected quartet accounting

Independent `row_control.py` takes the exact row census from the
previous domain proof and recomputes marking permutation orbits using
a separate codec; it matches the number of triples above. These 4,203
representatives account for exactly 469,519,118,798 graph-projected
ordered quartets in that normalization, or 926,475,631,273 in the
earlier 8,343 A-row normalization with the common-label swap only.
The word *projected* is important: these numbers count the earlier
finite graph search domain, not individually constructed physical
trees or quartets iterated by this algorithm. `ROWS.txt` records
the breakdown.

## Replay

Use `./replay.sh ROOTED_PROFILE_CATALOGUE [HASHED_CACHE]`,
C++20 and Lean 4.27. The cache is optional and its three exact input
files are checked by hash. The exact pinned earlier `rows.txt` can
also be used for optional independent projected-count verification.
Without a cache, the exact residual, profiles and ownership are
regenerated locally. The finite outer result is a C++ computation
with ordinary Lean local algebra and literal control, not a single
kernel theorem of all of the graph instances.
