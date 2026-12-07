# Corrected squarefree-class-gated 0.22170 dispatcher

The corrected deterministic O_epsilon(X^(2217/10000+epsilon)) bit-time
dispatcher lists all consecutive 3-full pairs with both endpoints at
most X. This improves the unaffected 1109/5000 (=.22180) predecessor,
SHA-256 af778f0aa53451daae5ae4390340f9098d8e4a9ef4ea23aa801b5b24f2cc9f9d.

An earlier all-swap .22170 attempt is invalid and not used: its
recovered class could be class 3, violating squarefreeness used in
the prime-power arguments. See CLASS-GATE-AUDIT.md for the proof and
the exact allowed pairs, and TWO-SHAPES.md for the conditional cusp
algebra restricted to the listed safe pairs. The named subset of local
arithmetic proofs from the pinned predecessor is included under
predecessor-22180/. No all-swap tape was reused.
For p=3 the ordinary post-first-shape fallback starts at 2pq+q.
Only (4,5) can promote the transpose; its ordinary fallback starts
at 2pq+2p. The corrected rule's exact bit-complexity argument does
not use any new unbounded factoring oracle or floating-only pruning.

Run ./run.sh in the extracted archive. It checks 16,038 finite exact
class-gate valuations (including nonsquarefree opposite class-3 bases)
and all 12 exact rational cover tapes. SUMMARY-22170-CORRECTED.log
gives aggregate query, cut, cell, depth and strict face slack numbers.
This is neither a Lean proof nor an existence/nonexistence resolution.
