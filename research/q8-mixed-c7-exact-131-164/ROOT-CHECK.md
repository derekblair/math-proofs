# Continuation of the mixed E41 axis-c7 exclusion (IDs 131–164)
 
The packet verifies 34 more of 205 fixed repair types, bringing the checked
prefix to 165 of 205 (IDs 0–164 inclusive). These 34 types have 183,395
visible models, of which 18,658 reach the field/halo stage and all 18,658
enter the terminal solver. No terminals pass in 6,516,738 visits.

Archive SHA-256: `bf0bde75ac1342c14ade15a3fc075914a1c44a6658349a3a7e60225a73dc8b96`.

Both manifests and the exact log verifier pass on cold extraction.
The six shared primary implementation/input files are byte-identical with
the preceding packet. A separate cold run independently reproduced ID 133.
For the 34-shape packet-specific replay use `replay-tranche.sh`; the generic
`REPLAY.md` inherited from the earlier packet describes full-run coverage.

This is computer-assisted and only concerns the mixed (8,16) odd-set,
41-even-square and axis-c7 reduction for candidate 683-edge graphs. IDs
165–204, other regimes, the unrestricted extremal number, and Lean
formalization are not verified by this packet.
