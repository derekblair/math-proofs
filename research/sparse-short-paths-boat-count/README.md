# Truly subquadratic exact short-path and boat counting

The [proof](PROOF.md) gives a deterministic $O(m^{1.991+\varepsilon})$ algorithm for counting ordinary simple paths on up to ten vertices, matching the model of the cited quadratic exact benchmark and allowing signed $O(\log m)$-bit edge weights. The same framework gives an algebraic bound for the weighted three-arm boat. It does not solve the combinatorial boat question, count longer paths, or claim implementation speed or publication priority.

Run `sh run-cold-check.sh` with Python 3. The replay checks the 58-block inventory, exact signed boat and near-clique kernels, and path partition inversion. It does not implement a high-performance matrix multiplication backend or certify the proof in Lean.
