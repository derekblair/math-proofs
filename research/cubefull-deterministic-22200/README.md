# Deterministic cubefull-pair listing at exponent 111/500

The same deterministic bit-complexity dispatcher now lists all consecutive cubefull pairs up to X in O(X^(111/500+ε)) time for every fixed ε>0 (exponent 0.22200, previously 0.22208 in this dispatcher). The two remaining cases close by extending exact first-nonminimal opposite-axis cusp recovery to ordered active pair (4,5). Coprime-degree slot collisions give a linear or exact-power reconstruction in the short coordinate; only the previously charged deterministic presieve and CRT branches are used.

All twelve rational certificate tapes replay using only Python's standard library. They include 110,768 strict exclusions and 288 search nodes, and 69,720 coefficient/recovery controls are checked separately. The earlier strip, CRT and coefficient bounds remain prerequisites. This is a listing-time upper bound for two 3-full endpoints, not a search for mixed 2-full/3-full pairs, a proof about existence, a Lean proof, or a literature priority assertion.

Concatenate the parts in order 00, 01, 02 to recover the archive with SHA-256 `afba59f3b430f7f50fc0b543f081852b2d33c489fa46168e5701ae33c8c1680c`. Extract it, then run `bash replay.sh` and `python3 control.py`. A fresh archive replay passed all exact checks.
