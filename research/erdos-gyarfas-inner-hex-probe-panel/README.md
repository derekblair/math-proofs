# Planar four-port probes for two width-15 inner hexes

[Proof and exact replay](PROOF.md): if the original graph avoids lengths 4, 8, 16, 32, 64 and 128, then either a nested cyclic 3-cut is available or the disk patch must realize at least three distinct surviving boundary-route events to satisfy the 1,224 planar probes. This leaves many abstract event combinations; it does not prove that they are realizable or rule out either configuration. No Lean verification.

Run `sh REPLAY.sh` with Python 3.

The replay label “unit-free” refers only to unit edges joining opposite ports; admissible adjacent unit paths are still present.
