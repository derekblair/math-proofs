# Order-79 one-ear clean-hexagon replay complete, conditional on lower tiers

All 558 canonical one-ear shards have identical terminal results from the two exact forbidden-path checkers. For each checker the ledger totals 77,166,124 search nodes, 3,152,674,858 path queries, and 2,019,271 strict downward transfers, with no witness and no cap. The last ear shard was checked directly; the in-progress split backup was not used.

A strict transfer lowers the number of ports at hexagon distance two and may enter a no-ear shell. Thus this completes the one-ear engine conditional on the clean no-ear cases and lower-tier induction, not the full order-79 obstruction or unrestricted Erdős–Gyárfás. Not Lean-verified.

Source SHA-256: `ff7e2f8f7ee16cd37ee62a746f46651218509efcfae1a46a75fed4747d43c246`. Extract and run `sha256sum -c SOURCE.sha256`, `python3 orbit79-burnside.py | cmp - BURNSIDE79.log`, `python3 port-orbits79.py | cmp - ORBITS79.log` and `python3 audit79-final.py ear | cmp - TERMINAL.log`. Fresh extraction reproduced all four checks. For raw computation build `suffix79-bidir.cc` with C++20, `-O3 -DTRANSFER`, adding `-DMITM` for the second checker. Run `run79-safe.sh` in ear mode over the frozen `EAR79.roster` for both binaries with a cap above the accepted node counts.
