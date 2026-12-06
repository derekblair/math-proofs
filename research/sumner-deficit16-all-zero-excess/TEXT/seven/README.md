# Sumner deficit 16: seven outward shapes at order 31 and above

This closes 910,813 disjoint previously uncertified strict reversal
classes of the zero-incoming-excess n−16 leaf-parent family. The
verified host order is 59 at n=31; the written stable transfer reaches
every n≥31. It does not certify order 30 or the other outward shapes.

The shape labels omit the reserved outgoing singleton.

| Shape | Old misses | New direct | Exact adaptive |
|---|---:|---:|---:|
| 4+10 | 819,320 | 504,804 | 314,516 |
| 1+6+7 | 55,136 | 41,362 | 13,774 |
| 1+5+8 | 32,338 | 27,524 | 4,814 |
| 2+6+6 | 2,256 | 2,184 | 72 |
| 1+1+6+6 | 1,128 | 1,092 | 36 |
| 4+4+6 | 530 | 371 | 159 |
| 4+5+5 | 105 | 63 | 42 |
| **Total** | **910,813** | **577,400** | **333,413** |

The rechecked width histogram for 4+10 is 8,106, 299,633, 6,364, 405,
8 at widths 3 through 7, totaling 1,377,416 exact model/tree checks.
For the six smaller shapes it is 1,891, 16,994, 9, 3 at widths 3
through 6, totaling 72,235 more checks. No failed literal remains.

Joined disjointly to the preceding #234 stable bound of
5,534,243,534, this proves at least 5,535,154,347 of the
5,536,584,069 eligible reversal classes for each n≥31. At most
1,429,722 raw proof cases remain unverified at these orders.

See PROOF-NOTES.md for the directed-arm and adaptive packing argument,
including exact same-set correspondence with the grouped weighted
outward calculation. Run `bash replay.sh` (Node.js, Python 3, GNU
coreutils), which regenerates all signed literals, compares hashes
and exact counts, checks literal canonical distinctness independently,
and regenerates adaptive receipts. It needs no network or generated
data. The optional full prior weighted comparison is
`node weighted-e0-shapes.js > yours.log && cmp yours.log SHAPES.log`;
it is not needed to regenerate the shape-specific proof.

These are exact computer-assisted theorem increments, not an
unrestricted Sumner proof, historical-priority claim, or Lean proof.
