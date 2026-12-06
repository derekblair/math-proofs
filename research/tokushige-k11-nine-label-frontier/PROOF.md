# The dimension-34 atlas has one nine-label shape left

This packet adds **423** disjoint profiles and brings the certified lower count to **118,030,176 of 118,030,185**. The sole remaining shape is **(2,4,4,4,4,4,4,4,4)**, with nine labels. This is neither a complete dimension-34 proof nor a Lean-verified atlas.

The new witnesses use two independent balanced mixed blocks with more than two source signatures in some blocks. The coordinate chunks of different blocks are disjoint. Each leftover part is homogeneous, and each target block-size shape belongs to the pinned positive coarsening closure. We independently enumerate the feasible color allocations within each chosen mixed block and take its exact coordinate-wise extrema (rather than using the transportation formula). The remaining homogeneous phases are enumerated exactly; a witness succeeds only when the combined extrema lie in all nine prefix intervals. This allows the existing balanced-refinement certificate to discharge every later rank for the same pool.

- For six shapes with at least seven singleton sizes, the two mixed groups are encoded by disjoint singleton bitmasks and optional chunks from the at most two larger positions. Full literal census and the original early-mask ledger certify all **369** residual labels.
- For one partially certified shape, both previous prefix programs replay exactly the same 18 labels missed by both earlier methods. A new label-specific witness passes on each of these 18. For the other shape, the earlier raw roster and new witness file both contain exactly the same 36 labels. In total the direct witness reduction certifies **54** labels.

Run `bash REPLAY.sh` with Python 3 and Node.js. The exact inputs, explicit group allocations, literal replay, preceding mask checks, and final disjoint tally are included. No heuristic output contributes.
