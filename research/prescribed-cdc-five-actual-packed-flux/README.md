# Actual five-label relative flux transport

This packet relates the exact five-label mathematical relabelling to the actual optimized `TerminalMain.mkMove` and `Move.flux` tables. The normalized visible bits are even high and odd low. The ordinary Lean `literal_row_col` theorem computes the exact packed destination, using a kernel finite comparison independent of the palette table.

The shipped `mkMove` low/high byte tables and row permutation are exhaustively checked against a direct one-hot image specification for all 120 literal label maps and all 65,536 argument words (7,864,320 pairs). This closed check is `native_decide`: it relies on Lean compilation/runtime. No such axiom is used in the ordinary theorems reflecting an accepted audit into `wordFullAudit_sound`, the actual output loop `actualFlux_fold`, bit membership `contains_actualFlux`, and `actualRelativeFlux`. Applying the finite compiled audit to that last theorem gives `actualRelativeFlux_checked`, with the compiler dependency recorded explicitly. The cut side is separately established in the literal cut-signature packet; this packet does not rebuild that proof.

This supplies the actual relative renaming operation, not an ordinary Lean proof of all catalogue coverage over arbitrary binary trees, and not a proof of the entire five- or six-mark problem by itself.
