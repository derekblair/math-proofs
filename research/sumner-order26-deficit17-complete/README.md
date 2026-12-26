# Complete order-26 marked-parent sector at deficit at most 17

[Theorem and dependency map](THEOREM.md): every oriented tree on 26 vertices with a leaf whose parent has at least nine opposite arcs appears in every 49-vertex tournament. The exact zero-excess recurrence starts with 1,091,711,076 marked rooted configurations; the left-aware admission leaves 406,152,824 weighted configurations, and ten disjoint verified refinements end at zero. These are weighted rooted types, not distinct trees. The [scaffold proof](ENDGAME.md) covers every last configuration without enumerating host tournaments. Known independent smaller caps and the previous deficit-15 host-49 proof are explicit dependencies.

Run `sh run-cold-check.sh` with Bash and Python 3. Pass `--deep` to regenerate both initial median-block ledgers and run the bundled cap and positive-excess controls (also needs Node.js). This is a marked sector, not every oriented tree on 26 vertices, the full conjecture, or Lean verification.
