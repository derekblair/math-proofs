# Complete ID82 focal c9 B12 5/7 marker by anchor stabilizer

This proof is conditional on the earlier structural bounds for the W16,
B12, 5/7 slice (including degree six exclusion, signature (3,2,2)
exclusion, all axis counts odd and at least nine). It closes the single
normalized marker ID82 under those hypotheses: it is not a claim about
any other marker or the unrestricted Q8 maximum.

## Exact structural quotient

The marker's ordered facets are not interchangeable. Its focal axis is
7 (zero-based); its marked projected Q7 points are the four-set
{0,3,5,121} on the first facet, empty on the second. The odd point
121 is fixed by any parity-preserving stabilizer. In coordinates
centered at 121 the three other points are respectively the binary
masks 120+1,120+2,120+4. Thus every permutation on {0,1,2} and
independently on {3,4,5,6} preserves the marked set. Conversely the
coordinate occurrence counts of the three centered masks distinguish
the two coordinate classes (one occurrence vs three); and fixing 121
determines the translation uniquely. Its parity is even because it
is the XOR of two masks of equal weight. The full parity-preserving
stabilizer fixing the focal axis and each facet is therefore S3×S4,
order 144. Every such automorphism preserves the projected direction
parities, since all seven are odd here, and the boundary weight and
parity split. It acts bijectively on legal crossing/facet states and
on actual square-free graphs, preserving their edge count. No
assumption about a transformed repair or gauge choice is used.

## Exhaustive roster and exact exclusion

For each of the 19 normalized boundary masks, the previously sealed
rooted disjoint-star/joins generator (tranche 2 archive SHA256
10967f1ec1486766a9ec161c1295929887656e234d7a3ec4885b319936bca0e3)
covers every 5/7 crossing graph in scope. After the independent
(3,2,2) global exclusion, marker ID82 has exactly 732 stems and 1,116
raw residual permutations (including the old prefix). Literal
permutations verify every rooted perfect matching and there are
exactly 120 distinct crossing graphs. The replay checks that the
19-mask set is preserved by every group element, no duplicate graph
is emitted, and that the computed group orbits partition the literal
roster. They are five orbits of size 24. Full slot rosters include a
repeated stem when its matchings give different crossing graphs.

An independent direct scan of each of 672 Q7 squares for every
crossing graph also exactly checks each outcome. Let D record those
squares whose crossing-edge count is odd, so it is the symmetric
difference of the facet parity sets. The two facets together must
contain 32 even-square incidences since 9 of the 41 are crossing.
Hence |D| must be even and at most 32, and their common overlap is
u=(32−|D|)/2. One orbit fails this first test. For each projected
axis i let b_i count the chosen crossings there plus the incidences
of D there. Reaching c_i≥9 requires at least
max(0,(9−b_i)/2) overlap squares through axis i. Each overlap square
uses any given axis at most once and two axes in total. Three more
orbits violate these necessary bounds.

The only surviving orbit contains the original crossing
((1,9),(1,17),(1,65),(25,57),(33,49),(41,57),(56,57),(57,59),(57,61)).
The exact decoder previously proved this source has only one legal
full parity state (archive SHA256
29c879fea5aae1187b8e835bfa3d036adb20d585264c69fcf3f89ca2839b988f).
The separate bounded exhaustive terminal proof refutes 683 for that
state (archive SHA256
9c7d895fdeaffda040a2fe4f2ea8f8941c4a12ed795f752ad284dd041d2fe753).
A graph over any other element of the surviving orbit would pull
back to such a graph over the source, impossible. Thus the 24
members of this orbit are all excluded. The orbit count does not
credit them as 24 independent terminal proofs.

Replay this packet with sh replay.sh, which uses only the archived
files; the cited immutable archives provide separate proof
dependencies for the earlier structural coverage and terminal claim.
