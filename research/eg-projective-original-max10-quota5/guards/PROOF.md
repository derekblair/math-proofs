# Natural projective max-ten: guards on uncontracted decagons

Let an original finite simple connected cubic graph have a polyhedral
cellular projective-plane embedding with every face of length at most
ten. Assume it avoids 4-, 8-, 16-, 32-cycles. Simultaneously contract
all original facial triangles, marking the resulting vertices. The
resulting simple connected polyhedral core has only sizes 5–10 and
labels P0/P1,H0/H4,B0/B3,O1/O2,N0/N1,X0, where letters denote degrees
5,6,7,8,9,10 and a suffix counts marks. Each core decagon X0 has
at least four neighbors of degree ≥7, no H4 neighbor, and at most
eight X0 neighbors. At exactly four larger neighbors its smaller
slots consist of one H0–P0–H0 run and three singleton runs, and all
four larger runs are singleton. Consequently the original graph must
have a target cycle if every original decagon that does not share an
edge with a facial triangle has at most three neighbors of shortened
size ≥7. Counting original sizes ≥7 instead is a simpler sufficient
condition. With unconstrained decagons this is only a reduction,
not the full natural-max-ten or Erdős–Gyárfás theorem, nor Lean.

## Transfer and small faces

The surface-preserving simultaneous triangle contraction and exact
original-face-length identity d+m are proved in the facial triangle
transfer archive SHA256
`4e232d556560f8382651960572f66919fe0e7abcdc02a43e29bdd60c91c11e74`.
The no-4 premise ensures disjoint triangles and simple resulting
core. For any length-d core cycle through m marks the lift lengths
are all integers d+m..d+2m. The natural bound is therefore d+m≤10
on every core face, not merely d≤10. In particular the sole
decagon type is X0.

A surviving core triangular face has two marks (T2); each of its
three edges is therefore marked at one or both ends. X0 cannot
touch it, and T2 also cannot meet T2 or the sole possible
four-sided label Q1 by simple pair boundary arithmetic. Its
canonical K4 patch has the three true center facets and all
neighbor degrees 5–9; restricting the old shield checker by
d+m≤10 yields 2,309 exact masks and none survives. At Q1's
unique marked corner neither X0 nor any old N2/N8/N9 can be a
marked holder by d+m≤10; the six actual-corner arithmetic
rows of the transfer proof are unchanged and all hit. Thus
degrees 3/4 disappear.

## Recover all smaller degree palettes without upper states

The exact adjacent-face boundary formula is d+e−2 with m+n−t
marks for a shared edge with t marked ends. Under d+m≤10
neither P4 nor P5 has even one compatible neighbor. The only
remaining types beyond the stated palette are H3 and B2.
Neither has adjacent marks; every mixed-edge neighbor is
P1 because all the former high alternatives exceed d+m≤10.
At H3 the three marks alternate, so all its rim seats are
P1. The earlier all-P1 H3 wheel proof applies unchanged:
it uses the selected core center and six exact P1 faces,
not degrees of any outside faces. Use the all-P1 companion
`ad5aef1d325a57ce0362d0873dac306a5784ba07f0e464066b55cf2105a0a3b4`
as pinned in the unrestricted max-eight palette proof.

For B2 its two marks are at cyclic distance two or three.
The earlier all-P1 B2 proof needs only those four P1
mixed-edge contacts when the mark distance is two;
its exterior degree lower bound five still holds. At mark
distance three there is an intervening ordinary edge whose
neighbor W must contact B2 and one of its P1s ordinarily.
The exact ordinary pairing allows P0,H0, or now X0.
In the first two cases the same earlier all-P1 proof
applies literally, including its intervening-face condition
(see unrestricted max-eight palette, §Necessary conditions
on B2). For the only new X0 case, use the actual unmarked
corner of B2,X0,P1 at one end of that ordinary central edge.
The marks of B2 are both forced: the far endpoint of its
edge to that P1, and the vertex one step beyond the other
end of the X0 edge along the center. Append the next P1
across the far B2–X0 aperture, enumerating all optional
previous contacts, gap orders and exact marks. Three
candidate masks all hit. Thus B2 disappears too.

## Decagon mixed-ring and degree restrictions

If X0 touches H4, choose that seat and its two consecutive
actual flanks on the ten-link. Their distinct identities
follow from the simple dual. Start with the actual center,
first flank and H4 triangle; append the other flank at the
far end of the center–H4 edge. Its contact to the first
flank is optional. For both flanks use the entire surviving
eleven-label palette, exact marks, all compatible optional
edges, orientations, cyclic orders and positive/actual
zero gap compositions. Shared vertices require shared
edges by cubicity and polyhedrality, so no other old
vertex intersections are possible. The pure-Python exact
search checks 1,369 compatible masks and finds no survivor.

On the X0 link, all smaller seats are thus P0/P1/H0.
Two P0 anywhere would be independent (their pair gives
8) and therefore make an induced two-leaf disk with X0,
whose simple boundary is 16. So there is at most one.
The actual three-face boundary with X0 excludes every
consecutive smaller pair except P0–H0 (both P0s already
forbidden, and P0/P1, P1/P1, P1/H0 and H0/H0 all hit by
length/mark arithmetic). Hence all smaller runs are
singleton except possibly a single H0–P0–H0 subrun, with
at most two extra smaller seats. If there are q larger
seats, 10−q≤q+2, so q≥4. Equality gives the claimed shape.
When every unshrunk decagon had q≤3, there would be no X0:
the core now has all face sizes 5–9 and the pinned joined
marked max-nine theorem finishes. Shortening cannot
increase a face size, so the stated sufficient unshortened
condition indeed implies the shortened one.

Finally suppose k≥9 of the X0 neighbors themselves
are X0. Fix any one, v. Its nonneighbors among those
k seats cannot contain consecutive seats a,b in the
actual cyclic link. Otherwise the three leaves v,a,b
with the X0 center form an actual two-edge gluing disk
from its center,a,b triangle with v attached by one
edge. All four faces are unmarked and have exactly
four shared edges, so its simple boundary is 32. Thus
the nonneighbors of v are an independent subset in
the cyclic-slot adjacency, excluding v's own adjacent
positions. For k=10 at most four vertices are possible
in the remaining 7-path, so every necessary induced
degree is at least five. For k=9 rotate so the occupied
seats form a 9-path; the independent-set bounds give
successive degrees at least 4,5,4,5,4,5,4,5,4. These
force total rim degree at least 50 or 40, respectively.
A simple projective graph on the center and the k
chosen vertices has at most 3(k+1)−3 edges, of which
k are spokes, leaving rim degree sum at most 4k.
Both contradict the computed lower bound.
