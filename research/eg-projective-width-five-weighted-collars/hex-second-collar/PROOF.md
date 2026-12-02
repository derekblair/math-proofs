# Width five: the all-hex collar closes through second maximum eighteen

Use the signed cut, polyhedral incidence and weighted collar of
the width-five packet
`d54a365d28a7b90c5483902a8c6a1f328a5329ec257f09b7f28e5e65e0329651`.
A simple cubic 3-connected graph has a polyhedral cellular
projective embedding of face-width at least three and edge-width
five. Assume some shortest essential cycle has five incident
faces, all of lengths at most nine. Then G has a power cycle
unless all five faces are hexagons (already checked). In that
case the five faces on the disc side of the next collar, along
the inner decagon R, are the **second collar**. We now prove G
has a power cycle if each of these five faces has length at
most **eighteen**, regardless of all distant face sizes.
The resulting new cycle in the final case has length64.
Full width five remains open, and no Lean is asserted.

## The hex cap metric

In the all-hex case R is a decagon with five alternating inward
ports, written w_0,..,w_4 in cyclic order. The exterior cap has
15 vertices (the essential C5, the five outward inner-ring
vertices, and the five midpoints on R). Exact simple exterior
path lengths between inward ports at cyclic distances one and two
are respectively {2,5,6,...,13} and {4,5,...,14}.
Any strict interior path can join any exterior path of the same
endpoints without unintended intersection, so target avoidance
forbids each offset producing a power. As before, distances
inside are at least12 and13 respectively, and a single
adjacent-port path of length14 is forbidden (14+2=16).
A nonadjacent-port path of any length18 through28 is forbidden
by the 32 target.

Let t_i be the strict interior connector length of the i-th
second-collar face, from w_i to w_(i+1). Its original face
length is t_i+2. The suppressed inner comparison graph P'
is cubic 3-connected plane with outer pentagon, as proved
in the preceding packet. Its polyhedrality gives the exact
intersection at consecutive second-collar faces: their
interior routes share precisely the common inward stub. Drop
both occurrences of that stub and concatenate at its interior
endpoint. This gives a strict interior route joining ports
of cyclic distance two, of length t_i+t_(i+1)−2. Since each
t≥12, the cap's 18..28 forbidden interval implies
t_i+t_(i+1)≥31, i.e. consecutive original second-collar face
lengths sum to at least35.

If any two nonconsecutive second-collar faces both have
t in {12,13}, their paths are either disjoint or intersect
in exactly one interior edge by cubic polyhedrality.
If disjoint, their noncrossing adjacent pair matching is
01|23 after relabeling the unused port 4. The cap allows a
completing two-path matching of every total length 6..12;
the exact check exhausts pairs of exterior disjoint
simple paths avoiding the other used ports. Their
interior length sum 24..26 therefore gives32. If the routes
have a shared edge, remove that edge and join the two
dangling branches at each endpoint instead. No other
intersections exist, so this produces two disjoint paths
in a different pairing, which must be the other noncrossing
matching 03|12, one pair nonadjacent and one adjacent.
The new total is at most26−2=24, contradicting the
12+13 distance lower bound. Consecutive pairs of course
already cannot coexist by the preceding inequality.
Thus at most one second-collar face can have length14/15,
none may have length16, and at least four have length≥17.

## The final four-face chain through local size eighteen

Assume every second-collar face size≤18, so t_i≤16.
The inequality on consecutive t sums forces each t_i≥15
(12/13 are too small even with a 16 neighbor; 14 was
already forbidden). Thus every t_i is 15 or16.

Consider the sphere dual of the planar inner compression
P'. The outer pentagon vertex and the five faces around it
give a wheel of distinct vertices, whose five true
centre triangles form a closed disk. Extra adjacency
between nonconsecutive rim faces must be drawn outside
this disk as noncrossing diagonals of its complementary
pentagon. There are at most two, and any two share an
endpoint. Omit that common endpoint from the rim (or
one endpoint of the sole diagonal, or any vertex if
there are none). The remaining four consecutive
second-collar faces are pairwise disjoint except precisely
the three consecutive intersections, their port stubs.
In particular their strict interior connectors
concatenate after deleting those three doubled stubs,
with no repeated vertex, to a simple strictly interior
path joining two cyclically adjacent ports.
Its length is the sum of their four t_i minus six,
thus in 54..58. The hex cap has an exterior route
of every length 6..10 between adjacent ports. Choose
the complementary length to obtain an actual 64-cycle.

## A precise local barrier

If the five second-collar faces have no nonconsecutive
contact, their connectors themselves form a simple
second weighted cycle after stripping the stubs. Enumerate
all simple cycles in the selected cap-plus-second-ring
(its five second ring edge lengths are t_i−2). The exact
294 linear forms give no misses with t_i≤16, as above.
With t_i≤17, the consecutive inequality still forces
t_i≥15, and the raw ten misses have exactly two dihedral
orbits: (16,16,17,17,17) and (16,17,16,17,17).
These are arithmetic obstructions of a subgraph only,
not actual realizable counterexamples; distant
connections, or chords at the second rim, could change
their status. The positive ≤18 result allows any
second-rim chords, and does not assume no chords.
All finite controls here are plain Python, no solver.
