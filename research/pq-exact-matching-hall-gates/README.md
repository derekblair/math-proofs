# Exact 8×8 seven-rook policy

Attains 93 field-word records per trustee for exact matching grants (5,952 total), and proves this is optimal within independent coordinate-threshold sharing even with arbitrary sparse per-gate cell eligibility. The same construction minimizes 130 gate count and 613 independent random field words. This is exact static information-theoretic sharing under the written model, not a production or arbitrary-MSP optimality claim.

Run `LEAN_BIN=/path/to/lean bash replay.sh` with Python 3 and GNU coreutils. The measured kernel is Lean 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52. `ExactRookHall.lean` only imports Std. No external packages, network, native evaluation, keys or traffic. Axioms are audited in LEAN.log. Python control independently recomputes the exact finite fixtures.
