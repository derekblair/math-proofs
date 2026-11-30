# Tomar pencil: exact stabilizer-size-two stratum

Primary mathematical setting: https://hexagonmath.org/pdf/2611.00389v1 .
This is the nonconcentrated four-subplane pencil chart model. It is not
a census of arbitrary projective planes, any pencil configuration not
represented by these charts, or other zero-stabilizer sizes.

The upstream-inventory.js census regenerates the exact packet records;
retaining only automorphism:2 gives S2-MASTER.log, 2,847 packet representatives,
62,643 canonical chart orbits, and 493,448 literal placements at the
fixed representative labels. For each packet generic-chart.js reconstructs
the full zero stabilizer inside S3^3 semidirect S3 and the compatible plane
relabelings (four lifts per zero stabilizer element); it checks that all
literal assignments partition into orbits and returns each orbit's least
original grid ordinal. The manifest independently checks the resulting
stabilizer, literal count, and orbit count against the master. It ranks
charts by master row order, then by increasing chart representative
ordinal. A chart identity is SHA256 of exactly the ASCII bytes
tomar-s2-v1:<comma-separated packet masks>:<ordinal> followed by newline.
The manifest retains all three masks and the literal ordinal, not just
their hash.

## Exact tests

All six unordered shared lines are checked as needed. Reversing the two
planes leaves the same points off the shared line, so the same ambient
resolution would partition them in either designation. If projection
fails, independently compare entire projected row sets. Otherwise the
original gauge-fixed finite-field emitter is independently checked
against the exact literal Latin-table cover count in all eight signs,
including zero counts. The compact literal option builder only caches
local 108-bit multiplicities computed by the same precise mask test;
the previously audited solver and constraints are unchanged. Each
emitted exterior is checked for full 780-point-pair incidence.

The concrete checks use the original set-based independent 38-column
geometric Algorithm X, cross-check exterior/inside tangent support,
and run original exact 81-block pair cover independently when necessary.
The optional mask-based geometry optimization and F3 split prototype
are not used here. Each worker tests an actual positive PG(3,3)
geometry fixture (1,296 matching rows, three admissible interior pairs
on the selected line). A survivor of all six separate checks would
not itself certify a compatible common choice of four interiors.

## Receipts and replay

Each of 123 disjoint half-open rank intervals in RANGES.txt runs the
complete pipeline. It records independent start/done receipts, exact
manifest/status SHA256, sources, relevant conservation counts and any
survivors. Full status streams need not be retained as files. Replay
with ./replay.sh to regenerate the master from the exact upstream source
and the complete set of fresh receipts, then verify the exact aggregate
digest. The default is two workers; select at most four via TOMAR_WORKERS.
Run python3 combine-receipts.py receipts 0 62643 to inspect an existing
run. Starts alone cannot claim rank coverage, and missing or overlapping
ranges cannot certify the stratum. This is exact program+written
reduction evidence, not a full Lean verification of incidence geometry.


## Resume in this workspace

Inventory SHA256: 15e6ed9fba4bbc2bf3249062a4cdc32224afdd208394dbc8e4ef4e199f48620a.
There are 122 ranges of 512 charts and one range of 179. Check exact
progress with the above reducer. If a controller has stopped, start
resume.sh; valid existing complete receipts are verified and skipped.
Do not launch simultaneous controllers. Retain exact hard candidate
data in any done receipt whose survivor count is nonzero. No complete
scope claim is available until every interval is verified and any
positive results are disclosed rather than counted as exclusions.
