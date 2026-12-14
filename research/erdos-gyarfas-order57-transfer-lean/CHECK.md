# Lean check of the order-57 last-seed transfer

Lean 4.34.1 proves the local geometric implication used in the [order-57 obstruction](../erdos-gyarfas-three-port-order57/PROOF.md). Given the explicit fixed edges, the cubic upper bound at the six selected vertices, symmetric loopless adjacency, and the exact degree-two neighborhood at port 18, it derives the chordless six-cycle's exact neighbors. It proves that the cycle is clean, the indicated antipodal ear is present, and exactly ports 15 and 16 lie at distance two.

This checks the transfer from the one remaining t=3 representative into the t=2 case. The separate numerical exclusions of all t=2 representatives, the rest of the arm exclusion, and the Erdős–Gyárfás conjecture are not formalized by this theorem.

Replay `lean -j 1 Order57CleanHexTransfer.lean`. The kernel reports only propext and Quot.sound for the transfer.
