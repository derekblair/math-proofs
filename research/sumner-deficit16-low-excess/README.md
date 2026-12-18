# Reproducible positive-low deficit-16 check

Run `./replay.sh` with Node.js and Python 3 (standard library only), GNU `sha256sum`
and sufficient local RAM and temporary disk. It regenerates signed branch rosters
and literal inputs, establishes the independent normalized order-30 roster join,
and reruns the two exact finite embedding searches and the independent audits.
The large data and receipts are regenerated, not embedded in this archive.
The selected first widths are 3, 4 and 5. Every normalization, input key, split
and count of exact models is checked; every injection and feedback witness is
checked during the corresponding solver run. The hashes pin exact outputs;
the audits run regardless of preexisting data.

See `PROOF.md` for the stable upward transfer only, and the separately checked
actual order-30 case. No order-29, pure-outward or high-inward theorem is asserted.
