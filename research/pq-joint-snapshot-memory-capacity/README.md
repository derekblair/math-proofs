# Exact protected-memory frontier for joint snapshots

[The proof](proof.md) gives a tight storage bound in an idealized rolling-state model where public snapshots and a terminal projection must jointly reveal no information about protected input words. The threshold version allows classical, passive adaptive reads of up to a prescribed number of distinct isolated custodians per cut. Both converses allow arbitrary nonlinear and randomized exact implementations.

Capacities are integer field-word slots. The model assumes isolated, non-rereadable output sinks and trusted refresh outside snapshot boundaries. It is not a KEM, a real deployment, an active-security guarantee, or a wire-bandwidth improvement.

Run `sha256sum -c SOURCE.sha256`, then compare `python3 control.py` to REPLAY.log. The finite controls cover rank conditions, exact input transcripts, ramp reconstructions and adaptive reads.
