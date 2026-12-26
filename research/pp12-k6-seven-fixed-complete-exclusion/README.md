# Complete seven-fixed class in the unsigned local model

A fixed-point-free local involution of the derived K12 one-factorization cannot
fix exactly seven of its eleven matching colors in this unsigned elation
semibiplane model. This excludes the seven-fixed class of the specified
reduction. It does **not** prove that no projective plane of order 12 exists,
nor address different involution classes or assert Lean verification.

There are fifteen unordered support-pair orbits. The equal double-triangle
pair is impossible by parity. The fourteen viable pairs give 1,052 normalized
residual skeletons and 161,304 free physical representatives. The seven
sibling packets cover ten of the viable pairs (71,954 representatives). The
four final distinct six-cycle pairs are:

| Second mask | Residual skeletons | Free physical representatives |
| --- | ---: | ---: |
| 13571 | 71 | 6,434 |
| 14467 | 118 | 16,604 |
| 6801 | 142 | 24,952 |
| 6324 | 186 | 41,360 |

Every free representative is rejected by two exact rooted quartet searches.
The final packets also check literal physical transport independently of the
quotienting calculation. The scope join verifies the complete support roster,
per-skeleton counts, both solver audits for each viable pair, and the parity
obstruction for the missing pair. See `FULL-F7.log` for the exact census.

From this directory, run `bash replay.sh` on GNU/Linux with Python 3 and a
C++17 compiler. This verifies the archive digests, replays all eleven source
packets (seven sibling folders and the four final packets), and compares the
joined output byte-for-byte with `FULL-F7.log`. For a quick census/digest
check without rerunning the solvers, use `bash replay.sh --join-only`.
The original compressed source packets are split into ASCII chunks to keep
individual files reviewable and transportable. The main proof sources and
method descriptions are unpacked from those checked packets at replay time.
