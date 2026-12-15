# ID4 repair index 1: bounded visible/halo sizing, no terminal search

This is the unique legal representative parity state from the
ID4 decoder archive (SHA256
6fb6d60099e0df648c0d9d68c5ec20b09ed41b175c6b38575ae0820e8ad21bea).
Repair index 1 is one of its two literal weight-nine repairs
(sizing archive SHA256
86cd2fde5bb2c5ac43acddfb50e4e67592413bdd8b1a15169a55fdea45f6b214).
It is a fixed repair: any actual graph in this parity state
would give an odd-square signing by toggling these nine edges.
The transformed mask and repair are preserved in fixed-inputs.json.

Reuse the previously audited bounded visible enumeration and
coupled halo constraint generator from ID82's separate terminal
proof (archive SHA256
9c7d895fdeaffda040a2fe4f2ea8f8941c4a12ed795f752ad284dd041d2fe753).
Only index 1 of ID4 was measured. Exactly 378,845 recursion visits
complete, beneath the fixed one-million cap. The 256 visible gauge
choices and 3,987 degree checks yield 1,573 local configurations;
the full coupled visible field reduces them to 323. The visible
graph is connected, so a listed induced-edge pattern determines
one gauge modulo its global flip, checked by each emitted -0
suffix. Exactly 14 profiles have an empty propagated option
domain at some halo vertex. The audit reruns all 14 without
emitting models and checks their exact IDs and failure reasons,
so the other 309 models cover the remaining necessary search.
The option-column range is 329–620 and integer-row range 835–1066.
Each row model is a *necessary* system for the halo.
The replay counts all generated systems, column/row ranges and
checks an ordered digest of the exact row-model bytes. No integer
terminal model is solved, no claim is made about the existence
of a 683-edge graph, and repair index 0 is not measured here.
