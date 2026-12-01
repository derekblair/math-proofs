# The full rim-local ten-face case at edge-width 15

Let a simple 3-connected cubic graph have a polyhedral embedding in the real
projective plane and a shortest essential cycle of length fifteen. If every
face incident to that cycle has length at most ten, the graph contains a
cycle of length 4, 8, 16 or 32. There is no limit on the length of other
faces, the number of incident decagons, or whether contacts with a decagon
are initially connected.

* [Connected contacts](PROOF.md) provides the exact, soundly learned collar
  contradiction for all 358 gap patterns.
* [Simultaneous reroute](REROUTE.md) replaces all disconnected contacts by
  connected contacts, with at most three newly exposed faces that might
  exceed ten. Their possible positions and certain neighboring edges
  are fixed by the reroutes.
* [Exceptional positions](EXCEPTIONS.md) closes all 210 one-face, 45
  two-face and 2 three-face exceptional scopes without assuming any
  length bound or modeling the unseen edges of those large faces.

Reproduce all three parts with `sh check.sh` under Python 3 and a C++17
compiler. The verifier requires zero residuals, exhausts all pattern
shards, regenerates the five-face compiler output and compares the
deterministic counts. The archived companion arguments spell out the
geometric inputs. This result is not a Lean formalization and does not
settle unrestricted edge-width 15 or the full Erdős–Gyárfás conjecture.
