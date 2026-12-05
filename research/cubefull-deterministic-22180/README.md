# Deterministic consecutive cubefull-pair listing at exponent 1109/5000

The same deterministic dispatcher now lists all pairs of consecutive positive cubefull integers up to X in O(X^(1109/5000+ε)) bit operations for every fixed ε>0, improving 0.22190 to 0.22180. It takes the faster of the prior direct continuation and a new p-adic continuation when the nonminimal common cusp has full contact. The new branch factors no unrestricted integer: it uses the permitted smooth-divisor step, exact common-content division, bounded-multiplicity local root covers, and CRT; a separate exact valuation recovery treats the zero-coefficient branch.

The all-case certificate has 141,552 trace queries, 120,554 strict rational cuts and 292 cells. Local modular controls check the common-content and repeated-root mechanisms independently. The earlier low-rank and analytic dispatcher inputs remain prerequisites. This is a listing-time bound, not a statement about existence, the mixed 2-full/3-full case, a Lean check, or literature priority.

Concatenate parts 00, 01, 02 in order. The resulting archive SHA-256 is `af778f0aa53451daae5ae4390340f9098d8e4a9ef4ea23aa801b5b24f2cc9f9d`. Extract and run `bash run.sh` for exact replay.
