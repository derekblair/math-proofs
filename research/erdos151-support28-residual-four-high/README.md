# Four high exceptional edges are impossible in profile (9,9,10,10)

This is the selected-minimal order-62 support-28 branch of Erdős #151.
An exceptional edge is high if its selected codegree is four. The
signed degree-twin orbit audit independently enumerates all 24
configurations with exactly four high exceptional edges. This includes
cases with an additional low or mid exceptional edge. The previously
proved |P23|<=2 and D<=3 bounds apply. The profile and conjecture are
not fully closed; this is a computer-assisted result, not Lean.

The replay uses both complete packet enumeration orders (which must
agree on the labeled seeds) and exact typed completion mode 0 across
the entire roster. All 24 cases have zero unexplored cap hits and zero
whole-terminal hits. A second completion strategy was also run on
22/24 configurations, but it is not required for this proof or for
this package. The per-case code variants implement the same necessary
selected-graph conditions; JOBS.tsv records which replay is used.

Base code is the previous signed skeleton and protected-chart replay.
The other implementations use stricter necessary conditions after the
exact low budget has been assigned. Any selected edge not fixed high
or low has exactly three common neighbors. For a pure ordinary
vertex, nonadjacent Wagner link slots have one or two common link
neighbors. A saturated or completed vertex guarantees that all
possible witnesses involving it are already among the exposed labels.
The graph is not extended with an impossible remaining degree deficit.
Swapping indistinguishable unfinished ordinary vertices in all five
signed constraint matrices preserves the state, so only one needs
to be considered for a common candidate slot.

The 31:34444 case has 121 signed seed representatives; independent
audit checks exactly indices 0 through 120. It is replayed in six
disjoint modulo classes, with representative 0 taken separately.
For that representative the exceptional edge 01 is mid, and its
two exceptional common neighbors are 2,3. The third common
neighbor must be some ordinary vertex, nonadjacent to both 2 and 3
(to avoid K4). The replay tries every compatible existing vertex
and one new unnamed vertex as that required witness. Also an ordinary
vertex with exactly two low and no high slots has nonadjacent low
neighbors, with disjoint neighborhoods within its link atlas.
Both facts are used only as necessary conditions in completion.

All positive Fano controls are checked by the wrapper. See SUMMARY.log
for exact completion node and coverage counts.
