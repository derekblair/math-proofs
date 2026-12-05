# Deterministic consecutive cubefull-pair listing at exponent 2219/10000

The same deterministic bit-complexity dispatcher now lists every pair of consecutive positive cubefull integers up to X in O(X^(2219/10000+ε)) for each fixed ε>0. This improves the certified 0.22200 to 0.22190. The first-nonminimal common-cusp extension is combined with three newly certified low-shape contact caps for ordered active exponents (3,5). The new exact rank ledger checks 9,250 profiles; standard-library replay checks all 12 rational certificate tapes with 115,969 strict exclusions. Source files explain the inherited strip and CRT prerequisites and bounds.

The result is an upper bound on listing time in the same model, not a proof of existence or nonexistence, an algorithm for the mixed powerful/cubefull problem, a Lean proof, or a literature priority claim.

Concatenate parts 00, 01, 02, 03 in order to recover the archive with SHA-256 `56b4cd74b65877576e80eda2099cb260518eb0c1b2fdad72857b34d3d423d02d`. Extract and run `bash run.sh`; the replay needs only Python's standard library.
