# Strictly subquadratic exact counting for all fixed patterns with at most eight edges

The [proof](PROOF.md) combines previously certified signed weighted block kernels with a complete new biconnected-support census. It applies to ordinary non-induced counts in arbitrary sparse input graphs, including disconnected patterns, in O(m^(1.991+ε)). An independent labeled enumeration certifies all 31 supports through eight edges and enumerates the 15 remaining nine-edge block obligations of this approach. It improves the named quadratic JCSS baseline on the stated class; it does not claim a practical speedup, a general nine-edge bound, publication priority, or Lean verification.

Run `sh replay.sh` with Python 3 and a C++17 compiler. The exact checks cover support completeness, membership in the pinned existing kernel menu, and 36 signed partition controls. They do not execute fast matrix multiplication.
