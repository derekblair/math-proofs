# Two moving layers with one initial moving plane

[The proof and experiment](proof.md) calculate when the first moving layer forces the next one to inflate, and bound the degree-two cohomology when both may be grouped. The separate mixed-tail recurrence covers arbitrary placements of the second move in the stated subproblem.

Run `sha256sum -c SOURCE.sha256`, then compare the combined output of `python3 first-squares.py` and `python3 grouped-control.py` to REPLAY.log. Run `python3 a36-scout.py` for the unresolved whole-order bound in SCOUT.log. The third field, the low-demand bit length, comes from the [uniform marked-demand check](../erdos1160-near-dyadic-uniform-marked-demand/README.md). This is not a proof at exponent 36 or a Lean verification.
