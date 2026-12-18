# Rooting fixed-side banks before enumeration

The fixed-bank census can retain an exact representative of each
chart orbit without first materializing all attained signed rows.
When the fixed side has one zero-centered correction, distinguish
that point. Otherwise choose the earliest point orbit represented
in the nonempty support. An action maps the distinguished point,
or some point in the earliest occupied orbit, to that orbit's
chosen root. Point-orbit membership and correction signs transport
under the chart group, so this restriction preserves coverage.

For each possible root the generator forces its inclusion,
excludes earlier point orbits as appropriate, and applies the same
suffix feasibility test as the compact census. Orbit images outside
the root restriction are skipped; any image satisfying it must be
present in the rooted roster. The generator verifies this membership
using full signed keys, without relying on hash equality.

| Control | All attained rows | Rooted rows | Exact canonical orbits | DFS nodes, original → rooted |
|---|---:|---:|---:|---:|
| Four active, no active zero | 2,100 | 150 | 5 | 359,114 → 26,557 |
| Six active, no active zero | 166,992 | 17,892 | 65 | 23,438,452 → 2,679,113 |
| Six active, one active zero | 274,120 | 68,530 | 130 | 86,247,672 → 10,930,390 |

The independent transpose-action checker matched all 200 canonical
signed orbit keys against the earlier census. These are exact control
counts, not a general runtime bound or a new count-17 exclusion.

Base64-decode [the source and replay archive](m25-r7-k17-rooted-banks-part-00).
Gzip SHA-256: `99b3bfdf96de01dca492f69d9b488ee2be054a673cafd6317d9c216b4c7074d2`.
Run `bash replay.sh` after extraction.
