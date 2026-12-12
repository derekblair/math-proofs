# Relative balanced demands on robust five-mark quotients

Fix a desired F2² load at each of the five marks summing to zero;
internal tree vertices still have load zero. The stem's color is NOT
prescribed. All profiles and cut frontiers from the ordinary five
proof apply unchanged.

For a split choose normalized stem A. If the half profiles are X,Y,
their sumset D=X+Y is exactly the attainable loads at that fixed
stem. A palette automorphism of a flow changes its stem and loads
together. Thus the attainable set with no prescribed stem is the full
palette hull of D. In packed demand coordinates (p,v) there is no odd
reference term, since this is a sum of two half fluxes. Normalized
D is invariant under tau=(p,v+p); the three coset representatives
can be taken as the identity, (v,p), and (p+v,v), corresponding to
the three possible images of A. Therefore the relative check asks
whether D united with those two images is full.

The rich-birth re-rooting argument still applies. A complete profile
intersects any translated nonempty partner. A horizontal row meets
any translated vertical column; it also meets any translated
tau-diagonal (translation changes only its intercept). Hence if a
pair of rich halves obstructs any load both halves are still
column-only, and neither can have inherited richness. A fixed load
that has no flow of ANY stem remains obstructed at every physical
split. This reasoning DOES NOT justify re-rooting an obstruction
with one original stem's color prescribed.

Likewise pure translation stabilizer K_ij still rules out the
obstruction: merge i and j, use the fixed-stem four-mark relative
theorem with the projection of the prescribed load, and pull back
and translate within K_ij. More generally, the sumset D itself
projects fully after every mark-pair merge by that relative theorem.
These tests do not need the desired loads to agree with mark order
or any other symmetry of the physical tree.

The relative computer scan rechecks closure and complementary cut
envelopes just as in the main proof. It retains every cut-possible
split for which the palette hull is not full and every two-mark
projection is full; it records the exact missing palette hull,
both profiles, and their projected complementary cut data.

## Completed result

The same 3,796 thin profiles and 48,011 rich births are checked,
with 628,544,295 relative child joins. After the sound strict
cardinality and rich/rich row shortcuts, the terminal scan has
15,279,935 split pairs passing the projected cut conditions.
Of these 673 have nonfull fixed-A sumset; 30 have nonfull palette
hull. Only 26 satisfy all necessary four-mark merge projections.

Every one of those 26 pairs has a rich birth with at least 244
points and a thin profile with at most eight points.
If some fixed balanced demand had no flow with ANY stem, the
rich-birth re-rooting split would give a vertex with three thin
incident half profiles. Re-root at each of its other two arms.
Every resulting split still obstructs that same original demand
and compares a thin half with a fork of two thin halves, hence
occurs among the tested profiles. The three thin arms each have
at most eight points. A fork of two such arms has at most 128
points, contradicting that the original rich birth has at least
244. Therefore every balanced demand has a flow, without
prescribing the color on any specific edge.

This is an exact finite computer proof, not end-to-end Lean.
RelativeRows.lean checks the 26 literal split sizes with ordinary
Lean; relative_orbit.py independently checks each literal missing
set using all six direct palette permutations, and checks their
encoding on all 256 possible loads. The main theorem depends on
the already established pinned-stem relative FOUR-mark theorem
for pure-pair-stabilizer pruning and the quotient projections.
It supplies the unpinned palette-hull version of those merge
projections for a six-mark attempt, not necessarily a fixed-stem
version.

## Simple structural extensions independent of this scan

The ordinary robust five-mark theorem immediately gives all rank-one
pair demands and all distinct-color triangle demands. Replace one
old leaf of mark i by a rooted gadget that retains one i-copy. For
any mark partition, a path from the old attachment to that retained
copy witnesses at least the old pendant's cut contribution. All
other old edges are unchanged, so robustness cannot decrease.

For a pair i,j take a fork with labels i and j. If the old stem is
c and the j-leaf has color b, the altered local flux is the old
flux plus b(e_i+e_j). Ordinary flow on the expanded robust quotient
therefore produces that pair demand on the original tree; choose a
global palette permutation to obtain any prescribed nonzero b.

For a triangle i,j,k take a first fork with the retained i-leaf
on one side and a fork to j,k on the other. The inner stem color
c becomes the load at i, and the two other colors at j,k are the
other loads. A global palette permutation realizes any prescribed
triple of distinct colors.

A slightly deeper rooted gadget guarantees at least two of the
three equal-pair partitions on any fixed four-label support. Choose
one base label i, reserve another label j for a single pendant,
and put the other two labels k,l on a pair of siblings. Attach
this rooted three-leaf gadget as the non-retained side of the new
fork at i. The old-load difference has one color on i and one of
k,l, and another color on j and the other of k,l; it never pairs
i with j. Run for each choice of excluded pairing. The resulting
reachable matchings therefore include at least two of the three,
but this does not itself guarantee an individually prescribed third.

A single replaced leaf whose complete local profile lies in one
fixed-label palette orbit cannot force any other demand type by
this argument. Every palette orbit has at most six elements,
and profile cardinality is monotone under each fork. Thus the
finite saturation of all profiles of size at most six includes
every potential local gadget (larger children cannot map down).
demand_gadgets.py gives seven canonical rooted profile orbits
through size six and finds only zero, pair, and triangle load
orbits after subtracting the original stem's contribution at any
label. This rules out the narrow mechanism, not the existence of
relative flows themselves.

## Replay

Compile relative.cpp with C++20 and run the command below. The
literal states.txt is reused from the ordinary five-mark proof;
the relative checker revalidates its closure.

    g++ -std=c++20 -O3 relative.cpp -o relative
    ./relative states.txt run-rows.txt 2>&1 | diff -u RELATIVE.log -
    diff -u RELATIVE-GHOSTS.txt run-rows.txt
    python relative_orbit.py run-rows.txt
    python demand_gadgets.py
    lean RelativeRows.lean
