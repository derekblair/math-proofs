# Complete third-fiber check for the first 24 width-22 pilot keys

The 24 selected retained-pair keys have 5,474,940 exact records and 350 raw residual rows. In the width-22 hidden-fiber check, the literal-occurrence and bitmap paths agree on 52,334 combinations and 4,564,437 classified profiles (3,792,219 triples and 772,218 sixes), zero unresolved. They share the same exact six-signature check and use different implementations for early hidden triple detection. The counts include records accepted early and do not count distinct realizable full arrays.

The exact pilot roster, per-key counts, source ranges, and every residual pair's atlas identity and canonical histogram were independently checked. This covers only the 24 pilot keys, not all no-eleven cases or all width 22. The established first-six cutoff remains 64; no new cutoff or Lean claim.

Archive SHA-256: `89e7251d30d0afadc5c51e508627b7e2607febac99e32ba1bbbd5b55f660da59`. Extract it together with the SHA-verified earlier width-23 atlas archive from [the cutoff-64 packet](../tokushige-cutoff64-complete/CUTOFF64-PROOF.md), keeping their relative root directories. Run `sha256sum -c PILOT22-SHA256SUMS`, then `bash toku22-third-pilot-worker/replay.sh`. Both executables rebuilt and all outputs matched in a fresh independent extraction.
