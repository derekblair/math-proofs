# Excluding the two degree-ten exceptions at support 29

At order 62, an edge-minimal triangle-Ramsey core of support 29 cannot have exactly two active vertices of degree ten and all other active vertices of degree eight. This result combines the earlier p≤2 exclusion and the [p≥5 replay and proof](../erdos151-support29-ten-ten-overlap/PROOF.md) with two terminal arguments here:

- [Overlap three](p3/PROOF.md): exact literal overlap catalogue and a low-bridge argument.
- [Overlap four](p4/PROOF.md): written adjacent-anchor contradiction with a verified scalar and four-vertex check.

This does not eliminate other rosters, other support sizes, or order 62 itself. The graph proofs are not Lean formalized; the withdrawn Wagner-cone criterion is not used.

```sh
sha256sum -c SOURCE.sha256
(cd p3 && sha256sum -c ORIGINAL.sha256 && node control.js | diff -u REPLAY.log -)
(cd p4 && sha256sum -c ORIGINAL.sha256 && node control.js | diff -u REPLAY.log -)
```
