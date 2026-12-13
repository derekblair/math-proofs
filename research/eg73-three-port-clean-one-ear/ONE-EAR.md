# Order-73 one-ear clean-hexagon shell: complete conditional replay

The order-73 search has exhausted the 558 canonical one-ear seeds with both the literal and meet-in-the-middle path engines. They agree on every shard: 10,992,229 residual nodes, 511,052,711 path queries and 290,296 downward transfers, with no capped or witnessed shard.

Each transfer lands at a strictly smaller number of ports at distance two from a clean hexagon. The finite reduction still requires the no-ear branch: a transfer may land there. This certificate therefore closes the one-ear search conditional on the no-ear exclusion and does not by itself raise the separator bound or settle order 73. It is not Lean-verified.

Extract the archive and run `sha256sum -c EAR73-SHA256SUMS`, `python3 port-orbits73.py | cmp - ORBITS73.log`, and `python3 audit73-final2.py ear | cmp - ROOT-EAR73.log`. For a full regeneration build suffix73-bidir.cc twice with C++20, optimizations, -D_GLIBCXX_ASSERTIONS and -DTRANSFER; include -DMITM only for the ear-mitm73 variant. Run `bash run73.sh ear SOLVER` followed by each row of EAR73.roster. Repeat the audit and reject any cap or nonmatching receipt. Archive SHA-256: 8e494bc5c30760eb5a83ea396beca888209e44ba922933b73a6a97a914960115.
