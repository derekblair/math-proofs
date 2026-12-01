# Lean audit of the sparse C4 five-case partition

Baseline: derekblair/math-proofs PR #254, research/sparse-four-cycle-rectangle/RESULT.md, Git blob 31119fca045ad5001dd1101a2f20ebddadce9efe.

The exact coefficient vector for every cyclic H/M/L word is one-hot. Each diagonal is visited once as an unordered endpoint pair; its complement consists of the two centers. In case 5 the two adjacent L vertices provide the unique L–L edge and one cyclic occurrence. The theorem also verifies invariance under rotation and reversal and the weighted identity for four arbitrary rational edge weights. This checks per-cycle coefficients, not graph enumeration code, matrix multiplication, or the complexity bound.

Replay with Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_PATH to this package directory and installed dependency library directories. Run `lean -o SparseC4Partition.olean SparseC4Partition.lean` then `lean Audit.lean`.

Arithmetic scope in the companion running-time proof: the arbitrary-field result uses separately chosen schemes from the all-field Corollary 4.17, with characteristic not two for the half corrections; its k=1 case also supplies the square exponent. Reduction of fixed rational schemes is used only for sufficiently large CRT primes, not as a way to get algorithms in every small characteristic. Neither arithmetic-backend statement is formalized by this Lean file.
