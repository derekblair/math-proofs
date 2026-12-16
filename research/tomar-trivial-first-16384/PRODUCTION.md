# Exact contiguous trivial-zero-stabilizer block [0,16,384)

This is a finite initial block under the pinned deterministic master
chart order, not the rank-stratified 4,096 pilot and not the entire
trivial-stabilizer stratum. Some charts may overlap the separate pilot.
The date-independent master SHA256 is
`346d583326f04a29eaaf7c4c50aa10cd19689e25180dc1abe149819af230677f`.
The formal scope, grid generation and tangency checks are explained in
README.md and the primary paper https://hexagonmath.org/pdf/2611.00389v1.

Sixteen 1,024-chart ranges cover the block, with exclusive start/done
receipts. The full old protocol independently cross-checks literal
Latin-table counts against the Gauss emitter for all eight signs on
each non-projected chart and keeps the independent geometry controls.
Of 16,384 charts: 1,220 projected failures; 14,144 affine-empty; 1,020
yielded 33,234 normalized exteriors. Concrete checks rejected every one:
28,960 by exterior support, 3,760 by interior-state support, and 514
by exhaustive pair-cover. There are no survivors within this block.
The scope digest is
`a04cb4dee329b44238ce97f1d02ab8cfdb6d879308deeb395117e1a1cdae0163`.

No output status logs are required: retained receipts contain exact
manifest and per-chart status-stream SHA256, source/attempt identity,
aggregate counts and resources. Rebuild and verify with
`./replay-production.sh`; expected all-interval exact digest is pinned
by PRODUCTION-0-16384.log. The start/done receipts from the original run
can themselves be checked with
`python3 combine-receipts.py PRODUCTION-0-16384 0 16384`.

Total old-protocol user CPU 649.65 s, system CPU 13.08 s, peak 344,532 KiB
per worker. The most expensive 1,024-chart range [2048,3072) produced
18,080 exteriors and took 219.98 user CPU s. Chart-rank adjacency is a
local schedule, not a random sample. Costs should not be extrapolated
linearly from this unusually rich initial block. The exact original
problem remains open; this is computer-validated finite scope, not
full Lean geometry.

TOMAR_F3_CROSSCHECK=1 optionally runs the distinct sign-solving audit.
See SPLIT.md for exact scope and Lean checks of the local value-split
logic. This does not change the old-protocol results.

## Completed separate F3 audit

All 16 ranges and all 16,384 chart statuses matched exact manifests
and complete old-protocol status digests under the separate finite-field
split spec. Its verified aggregate digest is the same scope digest above.
This is independent solving for the same geometric affine model; it does
not replace the old protocol's literal derivation. It independently checks
every sign's SAT/UNSAT decision; emission counts and negative geometry are
then checked as before. Use the included receipt linkage check:

```sh
python3 join-f3.py PRODUCTION-0-16384 F3-0-16384 RANGES-0-16384.txt
```

It should match F3-MATCH.log, reporting no missing ranges. F3 CPU ~721.02 s
vs old literal ~649.65 s on the exact same block; no speedup is claimed.
