# High-seat HK charge packing

Assuming the stated size and minimum scaled-deficit table, any list of cluster blocks with 64 through 71 seats and actual deficit strictly below 144 minus twice its seat total must consist of 11 size-six blocks, of type 30 except for at most one type 29. Consequently the only allowed seat total in that interval is 66. The condensed arithmetic proof uses natural-number bounds and residue restrictions; this packet does not verify the table extraction, graph/geometric transfer, or realizability of formally allowed cluster lists.

Replay with pinned Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_PATH to the local output and Mathlib library directories, compile `lean -o EGHKChargePacking.olean EGHKChargePacking.lean` then independently run `lean Audit.lean`.
