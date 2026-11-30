# Lean groundwork for the full Poisson replay

`bash verify-poisson-cache-base.sh lean -j1 --stdin` replays the 484700-byte stream with SHA-256 `d04c390193901aea3a02c5065af77f85c0098f7f716d99a37a137efb434845e2` under Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The run exited 0.

The proof kernel checks all 770 entries of the four directed decimal-free lookup tables and their exact equivalence to split exponential evaluation. It also verifies that the deterministic count-block generator covers exactly counts 0 through K, uses sound mode bounds, and converts any checked rectangle sum to a real-valued signed Poisson bound. Signed sums over an arbitrary eligible filtered subset are bounded by the two complete truncated signed sums.

The cached end-to-end arithmetic and complete numerical cover remain separate verification tasks. This is not an unrestricted IV.2 proof in Lean.
