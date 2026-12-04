# Coverage audit for the support-28 (9,9,10,10) profile

This is an independent case-coverage audit, not a replacement for the
individual shape reductions and exact replay packages. In the selected-minimal
order-62 support-28 branch, all exceptional signed graphs on degrees
(9,9,10,10) have one of the 973 degree-twin orbits below. In signed encoding,
an absent edge is 0; existing selected edges have exact codegree 2,3,4.
K4 on the exceptions is forbidden. Independently swapping the two vertices within
each equal-degree class generates all allowed relabelings of marked identities.

| High exceptional edges | Signed orbits excluded |
| ---: | ---: |
| 0 | 215 |
| 1 | 345 |
| 2 | 276 |
| 3 | 110 |
| 4 | 24 |
| 5 | 3 |

The one-high mode-0 necessary typed graph replay excludes 342 orbits.
The remaining three orbits were excluded using independent marked
exceptional chart projections and exact visibility/pseudo-Boolean
completion: 43:3243, 46:4323, and 47:34323. The separate SAT replay
packages audit their visibility census and rational ledger certificates,
then finish the remaining 113, 74, and 23 round-zero UNSAT formulas.
No unfinished candidate or timeout is counted. The other count bands
are excluded by exact typed graph completion mode 0 with zero cap and
whole-terminal counts, using the preceding |P23|<=2 and D<=3 reductions.

This closes the stated exceptional profile only. No Lean proof or
resolution of order 62 or Erdős #151 is claimed here.

## Replay the packaged checks

Decode the four archives, verify the manifest, and extract each into a separate directory:

```sh
for f in *.tar.gz.b64; do base64 -d "$f" > "${f%.b64}"; done
sha256sum -c SHA256SUMS
for f in *.tar.gz; do d="${f%.tar.gz}"; mkdir -p "$d"; tar -xzf "$f" -C "$d"; done
python3 portable-quartet-profile-closure/audit.py coverage-inputs \
  portable-quartet-profile-closure/PRIMARY-SAT-RECEIPTS.tsv
```

The coverage audit reconstructs the signed orbits independently. As a separate arithmetic cross-check, Burnside gives the high-edge count polynomial
`((3+t)^6-(2+t)^6+3*((3+t)^2*(3+t^2)^2-(2+t)^2*(2+t^2)^2))/4`.
It has coefficients `215,345,276,110,24,3`, in increasing powers of t. The nonidentity swaps within the degree-twin classes each fix two pair slots and swap two pairs of slots; subtracting the all-present assignments excludes K4.

For each of the two newly resolved statuses, follow its unpacked README and `replay.sh` for the underlying exact computation, not just the orbit audit. The archived original runs finished all formula indices. A separate cold replay for 46:4323 passed; the separate cold replay for 43:3243 was in progress at this checkpoint. The 47:34323 replay was published with the prior support-28 progress.
