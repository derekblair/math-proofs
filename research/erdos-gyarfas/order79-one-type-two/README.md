# Order-79 pure no-clean core with one ordinary type-two line

For the pure (37,33,99) reduced core with line roster (10,22,1,0), 23 of the 24 word rosters from the prior medium-contact filter are now excluded. Six fail the structural 000 guard and seventeen force a suitably unguarded no-full 001 root. The exact no-full solver closes 177 templates with 2,882,992 skeletons and 87,022,827 search nodes, without caps or witnesses. Ten relaxed controls pass an independent incidence-graph checker.

The remaining word roster consists of four 001 points, one 002, and twenty 011. Its no-full templates are also excluded, but its constant-full geometry is not. The archive records the remaining paired-root constraints separately, without claiming the profile is closed.

Source SHA-256: `b944788d60bc0d1e7dcf29ace2c17943a48968f3e1756da32cafc2c090145a49`. Extract and run `sha256sum -c SOURCE.sha256` and `python3 receipts.py | cmp - TERMINAL.log`. Run `JOBS=4 sh replay.sh` to regenerate the source-only exhaustive result and controls. This is not Lean-verified and does not settle order 79 or the conjecture.
