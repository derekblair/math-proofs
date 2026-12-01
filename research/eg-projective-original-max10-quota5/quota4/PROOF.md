# Natural max-ten: each uncontracted decagon needs at least five larger neighbors

In the setting and notation of the natural-max-ten decagon guard proof
(SHA256 `bc3741d40f1048f1fa72d1adf19be8327d1d1c2c2abd777d372c6b07915b1136`),
any avoiding X0 has at least **five** core neighbors of size ≥7.
Thus the original simple cubic polyhedral projective graph with
maximum face size ten has a cycle of length 4,8,16,32 if every original
decagon that does not border a facial triangle has at most **four**
neighbors of shortened size ≥7. Counting original instead of shortened
sizes is a sufficient stronger hypothesis. Arbitrary natural max-ten
is not concluded, and this is not Lean.

The guard proof removes all smaller exotic states from d+m≤10,
using the unconditional small-face and palette reductions; X0 cannot
see H4 and needs q≥4. If q=4, then exactly six lower smaller seats form
one run H0–P0–H0 (P0 unique) and three singleton H0/P1 runs, and each
of the four larger runs is singleton. Write the oriented typed
ten-link starting with H-P-H, followed by alternating one larger
and one smaller seat, ending on its last larger seat. Any actual
typed word appears up to reversal fixing the central P0. The general
rim label set is B0/B3/O1/O2/N0/N1/X0 for larger and H0/P1 for the
single smaller slots. No restriction on other faces' quotas is used.

The first exact check enumerates all possible ordered windows of three
consecutive neighbors of X0. They and X0 form a selected diamond
with both real center facets and optional end contact. Start from
the real X0–first–second triangle and append the third at the far
end of X0–second, with all endpoint orders, gap compositions and
marks. This yields 468 type windows from 215,138 compatible appended
masks, 8,682 surviving. Every long typed ring must obey these local
windows including across its cyclic seam. Generate the q=4 words
under this necessary test, then quotient by reversal; 811 remain.

Use their complete prefix trie so each known selected prefix is
worked only once. Begin with X0/H0/P0 and append each new slot
at the next actual center–last corner. Every new face is distinct
from the previous ones by the simple dual ten-link. Any extra
shared edge is represented among optional contacts, each with a
unique possible face contact; in cubic polyhedral incidence a
shared vertex would require a shared edge. Order and orient all
chosen shared edges along the new face, enumerate all positive
gaps and true zero gaps, and place every compatible mark.
If another old face already occupies the next aperture, it is
impossible to include a new distinct face at that vertex.
The final check requires the last face meet the first, without
imposing finer seam geometry (an overapprox).

Every selected core simple cycle whose mark-lift interval hits
4,8,16 or32 rejects that candidate. All trie branches die at
depth seven or earlier; there are 240,937 compatible masks at
that final tested depth and zero survive. So no q=4 X0 exists.

The speed-only native predicate fixes the cycle's minimum vertex,
uses a vertex bitset to enforce simplicity, tests one of the two
orientations at closure, and stops extending only when d+m≥32
after checking the present closure. Vertex counts <64 are asserted
and all bit arithmetic is exact. As an independent implementation
control 4,500 seeded masks compare it to explicit Python cycle
enumeration. Python still enumerates every face incidence/order/gap
and compatible mask.
