# Tomar pencil: exact stabilizer-size-four stratum

Primary mathematical setting: https://hexagonmath.org/pdf/2611.00389v1 .
This is the nonconcentrated four-subplane pencil chart model. It is not
a census of arbitrary projective planes, any pencil configuration not
represented by these charts, or other zero-stabilizer sizes.

The upstream-inventory.js census regenerates the exact packet records;
retaining only automorphism:4 gives S4-MASTER.log, 170 packet representatives,
12,435 canonical chart orbits, and 192,328 literal placements at the
fixed representative labels. For each packet generic-chart.js reconstructs
the full zero stabilizer inside S3^3 semidirect S3 and the compatible plane
relabelings (four lifts per zero stabilizer element); it checks that all
literal assignments partition into orbits and returns each orbit's least
original grid ordinal. The manifest independently checks the resulting
stabilizer, literal count, and orbit count against the master. It ranks
charts by master row order, then by increasing chart representative
ordinal. A chart identity is SHA256 of exactly the ASCII bytes
tomar-s4-v1:<comma-separated packet masks>:<ordinal> followed by newline.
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

Each of 25 disjoint half-open rank intervals in RANGES.txt runs the
complete pipeline. It records independent start/done receipts, exact
manifest/status SHA256, sources, relevant conservation counts and any
survivors. Full status streams need not be retained as files. Replay
with ./replay.sh to regenerate the master from the exact upstream source
and the complete set of fresh receipts, then verify the exact aggregate
digest. The default is two workers; select at most four via TOMAR_WORKERS.
Run python3 combine-receipts.py receipts 0 12435 to inspect an existing
run. Starts alone cannot claim rank coverage, and missing or overlapping
ranges cannot certify the stratum. This is exact program+written
reduction evidence, not a full Lean verification of incidence geometry.

## Exact conclusion

Every chart in this complete size-four stratum is excluded in the
stated model. All 25 intervals completed without gaps. Of 12,435 charts,
554 failed projection, 11,088 had no affine exterior, and 793 emitted
2,186 normalized exteriors. Every such exterior failed: 2,026 exterior
support, 80 inside-state support, and 80 exact pair-cover. No survivor
reached all six lines. Aggregate scope digest:
93d8b78af3f38c2bdb06601e443280e8efde45f8bdc602274d50b7d664cc6355.

A fresh upstream regeneration exactly matched the pinned 170-record
master. Independently generate the full stable rank manifest and verify
all 25 manifest digests with verify-manifests.py. The full manifest SHA
is a04896f678f95f33084c00678c9bb6796decf2131df108b5f432844b03938aed.
It is not necessary to distribute the raw manifest or raw per-chart
stdout; both are reproducible. Total original-protocol cost ~1,262.46
user CPU s, ~18.02 system CPU s, and maximum 329,740 KiB RSS per run child.
Scope.lean checks only the finite interval arithmetic, not the census
or incidence argument. The problem remains open outside the tested
strata and chart model.
