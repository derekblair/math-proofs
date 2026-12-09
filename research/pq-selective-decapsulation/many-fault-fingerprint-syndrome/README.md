# Many wrong returns with known erasures

[PROOF.md](PROOF.md) gives a synthetic selective KEM wrapper with a fixed
public sketch valid for every allowed subset, exact never-wrong safety,
polynomial local repair, and a sharp standalone fingerprint-localizer
wire lower bound. It preserves the prior synthetic threshold and pre-sketch pre-key
rank, at a wire cost versus old split-tag oracle calls. Conditional adaptive
QROM arguments are written, not Lean-mechanized or concrete hash results.
The shorter optional sketch is an exponential-work fixed-fault tradeoff.

Run `./replay.sh` with Lean 4.27 (Init only) and Python 3. Set LEAN_BIN if needed.
