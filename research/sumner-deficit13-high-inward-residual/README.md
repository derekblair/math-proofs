# Three further strict deficit-13 bins for every stable order

The [proof](PROOF.md) gives 4,635,119 new disjoint classes at every
order n≥25. It reduces the three large inward-excess bins to
small unrooted branch universality, using exact simultaneous
median-spine and adaptive-cluster certificates for all of their
orientations. The previous exact total of 31,830,181 increases
to 36,465,300 of 38,316,397, independently of any additional
outward-side follow-up. No universal or Lean proof is claimed.

Run `bash replay.sh` to verify the archive and exact adaptive
and population controls. Run `bash replay.sh --fresh` to
regenerate the complete branch census as well. Requires
Python 3, Node.js, GNU coreutils, and a C++20 compiler for the
fresh census. `FINAL-COLD.log` shows the reconstructed exact
counts, not a benchmark.
