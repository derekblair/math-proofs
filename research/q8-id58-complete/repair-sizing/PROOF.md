# ID58 positive parity state: exact repair enumeration and static terminal sizing only

Input is the unique representative parity state verified in decoder
archive SHA256 ba56238c53b5f7ad5336be2ba9e32347c9592961f93c49b9bf63426ed8c8f51f.
This report makes no claim about the existence of a 683-edge realization.

A repair is an ambient edge set whose square coboundary equals the
41-square parity defect. Let Z report its chosen vertical edges and
H0,H1 its two horizontal projections. Their XOR must equal
C XOR δZ, since the mixed-square coboundary includes precisely the
cut of Z. Thus |Z|+|C XOR δZ| <= 9 for repairs of weight at most nine.
For 3<=|Z|<=9, the recursively checked Q7 edge-isoperimetric cut
lower bounds 17,20,25,28,31,32,37 exceed 18−|Z|. Triangle inequality
with |C|=9 then forbids these sizes. The cut DP follows by splitting
an induced vertex set across one cube axis and bounding cross
matching by the smaller facet count. All 8,257 subsets with
|Z|<=2 are checked literally; only ∅,{10},{1,10} remain.

Every horizontal exclusive edge has a two-way placement, and
possible common edges outside their XOR spend two slots apiece.
For these Z there is at most one common edge; enumerate every such
assignment. Exactly two repairs of size 9 result (neither smaller).
Each covers exactly the given defect set by direct literal checks
of all 1,792 ambient squares. Each graph in the hypothetical
fixed parity state may be toggled by either of these fixed repairs
to an odd-square signing; requiring necessary conditions obtained
from one of the fixed repairs is sound.

The two normalized repairs and independently transformed defect
masks appear in fixed-inputs.json. The prior ID82 necessary
local procedure (design archive SHA256
7799b0f8ad6e6aa446c47f343c3c775d27d6a785d8a0ee4eef7b3ef71862490c)
provides static degree/gauge sizing. For repair index 1 the
visible graph is connected on 10 vertices with 11 induced edges,
46 halo vertices and 84 depth-two exterior vertices. All 256
relative visible gauges survive the local touched-square 2-SAT;
this is a relaxation, not a global graph. The static
degree-plus-gauge upper bound is 168,812,845 (ID82
index 1 had 240,404,907). Index 0 gives connected visible11,
halo49, 512 passing gauges and the larger bound 1,284,185,044.
Index 1 is accordingly the better first input for a bounded
coupled field prefilter. Exact coupled field counts and halo
integer terminal results are not measured in this packet.
