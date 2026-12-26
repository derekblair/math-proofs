# Two extensions of the high-polar Frattini-run bound

- [First low-polar choice in a fixed tail](proof.md): splits the first failure by independence of the pure quadratics. The bound counts terminal extensions over the marked base and resulting actions up to isomorphism, not tower flags or ordered bases. Its raw suffix formula requires there be no moving extension left.
- [One moving layer in a high-polar run](one-moving.md): determines the invariant degree-two loss through a regular or singular moving step. In the singular case the next fixed noninflated choice gives no degree-two growth. No bound on an indefinite run of noninflated steps is asserted.

Run `sha256sum -c SOURCE.sha256`, then compare `python3 control.py` to REPLAY.log. The elementary controls exercise the first-failure syzygy and square bookkeeping and the singular-square nondivisibility calculation. The general statements are proved in the two notes, not inferred from these examples. No whole new order comparison or Lean verification is claimed.
