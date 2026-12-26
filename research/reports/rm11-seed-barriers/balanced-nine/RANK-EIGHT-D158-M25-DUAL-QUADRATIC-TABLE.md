# Table-driven six-variable quadratic phase check

This experimental kernel accelerates a fixed-size stage of the
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
search. It does not rule out a new case or change the search's
asymptotic complexity.

For a quadratic Boolean function `Q` with its constant and linear
terms removed, precompute the signed Walsh spectrum and its bent
status. For an affine term `l·x + c`, the Walsh coefficient at
frequency `y` is the coefficient for `Q` at `y+l`, times
`(-1)^c`. Thus the signed spectrum of any bent candidate can be
reconstructed exactly by permuting and optionally complementing a
64-bit word. The other phase conditions and orbit selection are unchanged.
The 32,768 pure quadratic parts give a 256 KiB table.

On three count-13 fixed-row inputs, median wall times over five
interleaved runs, including process startup and table loading, were:

| Slot | Walsh per candidate | Precomputed table |
|---|---:|---:|
| 0-3-0-7-0 | 385.77 ms | 107.32 ms |
| 0-6-0-1-1 | 48.98 ms | 18.88 ms |
| 0-7-0-1-0 | 28.01 ms | 11.59 ms |

Eight count-13 and count-15 controls reproduce the same phase streams
and terminal counts byte for byte. These are measurements of this
kernel, not a new algorithmic complexity bound or an end-to-end speed
claim. The initial exclusion runs used the reference kernel.

[Replay archive, base64](m25-r7-dual-table-1342-part-00). Gzip SHA-256:
`ccf3650b6c0a48993e5c66a3fd6bc65632357a3dcff4b598b6a0b09db1f36a42`.
Decode, extract and run `bash replay.sh` using a C++20 compiler.

[Fresh replay transcript](m25-r7-dual-table-1342-replay.log)

## Independent table audit

A second checker verifies all 32,768 table entries. It constructs
the polar alternating form and splits off symplectic planes, without
using a Walsh transform. In a full-rank plane spanned by `u,v`,
the character sum is twice the sign determined by
`(Q(u)+y·u)(Q(v)+y·v)` over the two-element field. The three
plane sums multiply to give the sign and magnitude of the full
coefficient. A nonzero radical makes the candidate non-bent.
This independently reproduces all 888,832 bent Walsh signs and
all non-bent sentinels. It does not check the subsequent lift or
opposite-side search.

After generating `qtable.bin` from the archive, build and run
[m25-dual-table-verify-symplectic.cpp](m25-dual-table-verify-symplectic.cpp)
with a C++20 compiler, passing `qtable.bin` as its only argument.
[Verification output](m25-dual-table-verify-symplectic.log).

The table checker then matched the reference byte for byte in
[64 additional rooted rows](m25-r7-dual-table-64-orbits.log).
Subsequent active-side runs use the table checker, while reference
regeneration remains available for the exclusion archives.

For later slots, an empty phase stream with a verified zero-phase
terminal can bypass lift and pin generation. The [terminal writer](m25-empty-phase-terminal.sh)
reproduces the full inner log byte for byte on
[64 previously generated empty-phase controls](m25-empty-phase-controls.log).
Resumed slots also build moment inputs only for unsealed representatives.
The reference regenerators remain unchanged.
