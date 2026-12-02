# Projective Erdős–Gyárfás at edge-width 33

[Main proof and exact replay](PROOF.md): with face-width at least three and edge-width at least 33, every finite simple cubic 3-connected projective map has a contractible power-of-two cycle. At edge-width exactly 32 the shortest essential cycle supplies a power of two without contractibility. There is no restriction on facial lengths.

[Lean component](lean/README.md): the kernel checks the finite deficit packing if the original discharging bounds are supplied. The main proof uses published Heckman–Krakovski discharging bounds and exact Python replays of the new finite graph argument. Neither the original integer programs nor the graph transfer are Lean-verified here. The lower edge-width range and the full Erdős–Gyárfás conjecture remain open. No publication-priority claim.
