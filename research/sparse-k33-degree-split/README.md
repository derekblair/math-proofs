# Standalone exact sparse K3,3 counting

The [proof](PROOF.md) gives deterministic O(m^(1.950+ε)) for the ordinary signed weighted non-induced K3,3 count. A low-low edge reduces the sparse case to one bounded-size weighted four-cycle. The other cases use common-neighbor tensors from the whole high side. Partition inversion uses the same algorithm on all needed smaller bicliques, so the standalone bound is not limited by older quotient kernels.

In the [previous nine-edge reduction](../sparse-nine-edge-two-obstructions/PROOF.md), only the triangular prism is now left unresolved by this approach. The tests independently compare exact signed small instances and all 64 disjoint degree-class masks. Run `sh replay.sh` with Python 3. No practical speed, global priority, or Lean claim.
