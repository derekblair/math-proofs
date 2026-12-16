# Original exact size-one census, ranks 262144–393215

The next 131,072 stable chart ranks form four disjoint consecutive blocks of 32,768, covered by 130 immutable range receipts. The last block reuses the already complete original exact receipt at [378202,378203); the containing 1,024-chart range is split on both sides of it instead of checking that rank twice. All receipt hashes, including the singleton, were verified against each block's fully regenerated manifest. The code and master digest are unchanged; no new affine or geometry backend was enabled.

Among these ranks, 3,988 fail projection, 125,886 have no affine assignment, and 1,198 emit 4,123 concrete exteriors. All exteriors are excluded, 3,858 by support, 220 by inside, and 45 by exact cover. The unchanged original production prefix is now [0,393216). The rest of the size-one chart stratum and the general projective-plane problem remain open.

`AGGREGATE.json` records the frozen scope and manifest hash for each block. Use `bash replay.sh 262144 294912` to replay a block, or supply the endpoints of any other archived block. The certificate includes original complete start/done receipts and the same computational source.
