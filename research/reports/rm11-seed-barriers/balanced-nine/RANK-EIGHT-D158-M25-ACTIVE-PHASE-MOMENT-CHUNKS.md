# Blockwise moment checks for active-half phases

The active-half phase checker now has an experimental blockwise
version alongside the [existing quadratic table](RANK-EIGHT-D158-M25-DUAL-QUADRATIC-TABLE.md).
For a candidate bent dual phase `D`, the primal phase is
`H(D)/8`, where `H` is the unnormalized Walsh transform.
Walsh inversion gives `H(H(D)/8) = 8D`. Thus the active-support
sign constraints also imply the alignment sum `8p`, where `p`
is the number of signed active sites. The checker verifies the
support mask directly and combines the other two moment filters
using associative block sums and gcds.

All nine fixtures match the prior output and terminal records byte
for byte. In one paired run the table checker took 0.331 seconds
across the fixtures and the new version took 0.070 seconds,
including startup and table loading. This measures one kernel,
not the full search. The version has not yet been used for an
exclusion run.

[Reproduction archive, base64](m25-r7-active-moments-1452-part-00).
Gzip SHA-256:
`1fb6ba486e244e559f20e86d87b0e642f7cc13d5d76e77497e679b196867c52a`.
Decode, extract and run `bash replay.sh` with a C++20 compiler.
