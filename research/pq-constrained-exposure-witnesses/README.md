# Minimal fixed archive witnesses under restricted exposures

For the ideal archive model, each legal live set L and budget-connected C⊆L imposes an interval of allowed witness supports C⊆H⊆L. When the defining raw exposure and releases are jointly realizable, the exact minimum witness family size is the chromatic number of the conflict graph of these intervals. With intersection-closed live sets, the closure images give an explicit optimum. Trimming each class to the union of the budget-connected sets forcing it simultaneously minimizes every route-tail witness count among all sufficient families, not just the smallest ones.

The replay checks 965 exact family optima, 4,551 literal weighted optima, and 168 block-contraction cases. For g contiguous independently exposed blocks and no exceptional pair replies, the optimal family has exactly g(g+1)/2 supports. This is conditional on the existing ideal archive model and does not claim stronger cryptographic primitives, a new KEM, or production security.

Source SHA-256: `119b776390a37a2e7a3d63add72ae70dc76a1019a23faa97407863df1d04d50f`. Extract and run `sha256sum -c SOURCE.sha256` and `python3 control.py | cmp - REPLAY.log`.
