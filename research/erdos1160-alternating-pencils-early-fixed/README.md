# Alternating matrix pencils for early fixed Frattini steps

[The proof](proof.md) uses the classical binary alternating-pencil classification to count two fixed quadratics jointly, including a precisely scoped adjustment when a fixed step does not inflate and when one moving layer intervenes. It does not generalize simultaneous normalization to chosen nonnormal lifts.

Use `sha256sum -c SOURCE.sha256`, then compare `sh replay.sh` to REPLAY.log. The orbit controls compare the classical product to a literal GL-transvection census in small dimensions. The normalized bar controls enumerate all nonzero first- and second-step cohomology classes over the rank-two elementary base, and check cup injectivity in all noninflated cases. The controls do not establish a new full group-order comparison or Lean verification, and the underlying pencil classification is credited to prior work.
