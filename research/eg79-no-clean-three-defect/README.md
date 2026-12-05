# Exclusion of the order-79 three-defect nonpure core

For the no-clean core (34,33,96), there are 8,366 residual arithmetic signatures after the verified baseline. The elementary weak-guard budget leaves 1,665; the mixed strong and weak budget excludes all of these, with minimum strict deficit 6. The proof applies in the same girth/no-C16 core model. It is not a proof of all order 79, and is not Lean-verified.

Archive SHA-256: `46632bd82b8f683f8ac423ed117610f60ae731e78de3e793cef20d7835d1d3f2`. In a cold extraction, run `sha256sum -c SOURCE.sha256`, `node local.js > escapes.json` and `python3 bounds.py | cmp - SUMMARY.log`. The source, arithmetic and replay agreed after independent extraction.
