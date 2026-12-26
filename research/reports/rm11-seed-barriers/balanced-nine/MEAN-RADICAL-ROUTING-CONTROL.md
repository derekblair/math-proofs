# Mean replay: reuse the already-verified radical

The external driver already checks that the nonzero support of W
equals the claimed affine hyperplane x dot z = h for all 128
points. That hyperplane determines its nonzero normal z uniquely
over the binary field. The least nonnegative point whose parity
against z is one is its least set bit. The experimental version
uses those facts to pass z directly to the mean predicate and avoid
searching all 127 possible normals. The fallback remains for the
other caller. It also represents the small set of corrections by an
array of membership bits instead of repeatedly scanning that list.
The original ordering and subsequent mean rules are unchanged.

The first sealed block of residue 0 on each of charts 69, 83 and 87
matched byte-for-byte against the rebuilt baseline and the sealed
expected output: 24,576 input pins, 26,027 calls, zero survivors.
Two sequential trials per variant were alternated on each block.
The results do not support a consistent wall-clock speedup, so the
experiment stays off in production. It adds no exclusions; the
branch stays at 127 of 167 exact external cases, not Lean certificates.

To reproduce, apply each patch to a separate file alongside the
other patched file. Compile both the original driver and the patched
driver with C++20, -O3 and -mpopcnt, keeping assertions enabled.
From the continuation directory, run
`python3 mean31-radical-control.py BASELINE_BINARY EXPERIMENT_BINARY`.
