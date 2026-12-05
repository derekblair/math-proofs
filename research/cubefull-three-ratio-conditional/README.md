# Near-balanced three-ratio auxiliary construction

`JETS.md` gives a first determinant with no fixed bases, and a second independent determinant under explicit local conditioning or repeated-root hypotheses. `CORNERS.md` gives direct exact recovery, without a transversality assumption, when a first factor has one of eight particular forms. In those guarded corner cases the generation and recovery cost is X^(0.17+o(1)); that is **not** a global listing bound or a claim that the first factors always have one of these forms. Singular/unconditioned non-corner branches and general curve recovery remain open. The global listing exponent in this PR remains 0.2281.

Run `sh REPLAY.sh` to reproduce the exact finite weight calculations and all eight corner extractor controls. The fixtures use canonical base encodings, not actual consecutive cubefull pairs.
