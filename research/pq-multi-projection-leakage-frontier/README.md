# Exact memory–leakage frontier with public projections at each cut

[The theorem and proof](proof.md) give the minimum Shannon leakage for fixed public projection rows and integer protected-memory budgets in the idealized rolling-state model. Overlap among the official rows can cause unavoidable leakage; the result quantifies that baseline separately from the loss caused by insufficient private storage. It includes passive, adaptive reads of a bounded number of isolated custodians under trusted repacking. It is not a KEM, an active-security claim, or a deployed protocol.

Run `sha256sum -c SOURCE.sha256`, then compare `python3 control.py` to REPLAY.log. The finite tests include exhaustive small linear subspaces, literal input traces, and threshold peaks.
