# Cofactor 81: normal branch, exceptional quotients classified

For all nonnegative a, a common rankwise allocation bounds the number of groups of order 81·2^a for which G/O₂(G) has a normal Sylow 3-subgroup. The target is the exact order 2^(a+7). This covers all fifteen odd Sylow types in that branch and reserves target capacity for the exceptional census. Published counts cover the entire comparison at a=0–4.

The proof also classifies the possible exceptional quotient images for a nonnormal Sylow 3-subgroup. This is not a bound on the count of all lifts from those images when a≥5, and does not close the cofactor-81 comparison or Erdős #1160. There is no end-to-end Lean verification.

Run `sh replay.sh` with Node.js and Python 3 to check the two exact finite ranges, the low-rank rational mesh, and the analytic tail from a=544. Finite ranges 5–11 and 12–543 have minimum positive margins of 15 and 5 outward bits after the stated shared reserve.
