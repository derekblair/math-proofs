# Exact sparse counting for matching-subdivided K4

Three previously unsupported ten-edge homomorphism kernels have an unrestricted algorithm with running time O(m^(425/216+ε)), where m is the number of host edges. The allowed virtual sides of K4 form a matching and have path lengths [5], [2,4], or [3,3]. Edge and vertex factors can be signed independently. There is no host-density promise.

The exact catalog closure raises the unrestricted frontier from 89 to 92 weighted homomorphism kernels and from 78 to 79 ordinary injective counts, out of 111 biconnected ten-edge pattern types. The single length-five side yields the new ordinary count; the other two have unresolved proper quotients. The rest of the frontier retains its prior bound. This does not claim a faster exact sparse K5 algorithm, measured speedup, or priority for the individual pattern exponents.

Run `sh replay.sh` from a checkout of this PR. It checks 390 signed literal comparisons and regenerates the open-ear/quotient ledger against the pinned baseline census.
