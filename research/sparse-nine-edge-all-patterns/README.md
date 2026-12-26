# All fixed graph patterns with at most nine edges

The [proof](PROOF.md) counts ordinary non-induced copies of every fixed simple pattern with at most nine edges in deterministic **O(m^(1.999+ε))** on an m-edge host, including signed weights and disconnected patterns. The final missing weighted kernel, the triangular prism, takes O(m^(1.987+ε)) for its homomorphism count. Together with the previous K3,3 kernel and the independently enumerated block census, this removes both remaining terms from the earlier reduction.

This is a strict power improvement on the named [quadratic JCSS bound](https://doi.org/10.1016/j.jcss.2025.103728) for that whole class. It is not a practical-speed benchmark, a general ten-edge result, a priority claim, or Lean verification.

Run `sh replay.sh` with Python 3 for the pinned census/overlap and independent exact signed arithmetic controls.
