# The (9,9,10,10) profile needs a high exceptional edge

In the selected-minimal order-62 support-28 Erdős #151 reduction,
suppose the exceptional degree profile is (9,9,10,10) and a
high edge means selected codegree four. This checkpoint excludes
the whole branch with no high edge joining two exceptions. Edges
among exceptions may have selected codegree two or three, or be
absent; this includes both adjacency cases for the two degree-ten
exceptions. The full profile, order 62, and Erdős #151 remain open.

The previous packets prove |P23|<=2 and D<=3, where P23 is the
ordinary common high-neighbor group of the degree-ten pair and
D is the total reciprocal-bridge count. The other P groups each
have a degree-nine parent, which has at most three high slots and
at most one edge on them; each such group has size at most three
and at most one bridge. A nonempty P group requires its parents
nonadjacent. Every reciprocal component with an edge is therefore
a two-vertex path. Its outside common receivers must be distinct
(otherwise a triangle in a parent's link) and nonadjacent by
reciprocal-path.md. The signed packet generator applies both
constraints after fixing the ordinary high vertices' low receivers.

NoHigh.js inherits the complete signed skeleton enumeration and
typed completion. The numerical surplus bound Q/2+R<=x+D-k,
where x/k count high/low exceptional edges, has x=0 in this packet.
The mixed-radix group census permits size 0–2 for P23 and 0–3
for every other group, and D is capped at three. All signed
case representatives are covered; no other case conditions
are imposed. The exact chart-injection filters preserve all
known positive/negative adjacency and signed slots. Low edges
are fully assigned at packet generation. A tentative local
link edge is rejected if it already forces excess selected
codegree or a K4 among its known common neighbors. The seed
isomorphism test preserves the five adjacency/sign matrices
and fixes exceptional degrees, allowing the two degree twins
to exchange. Its legacy output label is “fixed-exception.”

The two packet orders give identical labeled seeds and both
completion modes have zero cap and whole-terminal counts in
every signed case. Both Fano controls pass in every family.
An independent Python orbit audit enumerates 215 signed
configurations across 28 underlying families and reports
610,834 completion visits, maximum partial order 23.
No Lean claim is made. Run ./replay.sh in the repository to
regenerate all three protected chart inputs from the sibling
atlas source, or pass --atlas-dir DIRECTORY for hash-pinned inputs.
