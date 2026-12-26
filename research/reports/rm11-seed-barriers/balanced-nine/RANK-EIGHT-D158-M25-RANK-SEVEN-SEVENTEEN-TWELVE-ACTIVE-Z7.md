# Twelve active corrections at radical 7: count-17 exclusion

The normalized slot `(q,p,a,z,h)=(0,12,0,7,1)` in the 25-point,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
has no extension. This is an exact external computation, not a Lean
proof. The corresponding radical-67 slot remains open.

The fixed inactive bank has 2,754 attained rows and 33 orbit
representatives. Per-representative stabilizers and the affine parity
join exhaust 11,503,227 lift branches in 11,246 shards. All branch
indexes and terminal totals were checked. Both final checkers reject
all 6,992 local pins at quota zero. A separate checker confirms
the quota count and verifies 256 direct Walsh controls.

The archive regenerates the lift inputs with a compiled version of the
same integer filter. Its output is byte-identical to the original filter
on three earlier banks and matches the stored lift-input digest of
the first 299,483-branch representative in this slot. The live exact
campaign used the original filter. The archive checks every input
digest before accepting its replay, but a full extracted replay with
the compiled filter has not yet completed.

Concatenate [part 0](m25-r7-k17-p12-z7-part-00) and
[part 1](m25-r7-k17-p12-z7-part-01), then base64-decode.
Gzip SHA-256: `7e071840f59cde8310809ea5cdaee900de1ba78c8cbfa4ed89cb8ed95b73bc86`.
Run `bash replay.sh` after extraction.
