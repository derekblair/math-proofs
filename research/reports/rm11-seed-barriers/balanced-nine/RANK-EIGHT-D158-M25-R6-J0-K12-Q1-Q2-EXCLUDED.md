# Rank-six class-zero count twelve: quotas one and two excluded

The half-distance-158, weight-136, minimum-cut-eight 25-point chart
of Lou–Xu–Wang Open Problem 1 has no rank-six, class-zero short-side
correction of count 12 with exactly one or exactly two corrected
centered-zero sites. The earlier [quota-zero case](RANK-EIGHT-D158-M25-R6-J0-K12-Q0-EXCLUDED.md)
is also excluded. Quotas three through six are not excluded here.
This is exact external computation, not a proof in Lean and not
a resolution of the original balanced-nine problem.

| Zero-site quota | Exact search partition | Directly checked pins | Signed orbit representatives | Opposite tests | Survivors |
|---|---|---:|---:|---:|---:|
| 1 | All 16 XOR residues | 1,252,573 | 8,493 | 16,772 | 0 |
| 2 | All 58 fixed signed zero-pair orbits | 28,521 | 13,228 | 16,920 | 0 |

For quota one, residues 0–8 ran with the unfiltered packed join
and residues 9–15 with the [canonical affine-shear filter](M25-K12-CANONICAL-AFFINE-SHEARS.md).
A globally least support survives both filters; the unfiltered
shards are supersets, so the combined partition retains a support
from every orbit. A separate character-matrix replay checked the
signed pins at all 128 frequencies. Independent full signed group
re-expansion assigned all 1,252,573 pins to exactly one retained
representative.

For quota two, the [58-case atlas](M25-K12-Q2-FIXED-SIGNED-ZERO-PAIRS.md)
partitions all 4,140 ways to choose two signed zero sites. Each
conditional ten-site join rechecked palette, phase and capacity.
Case 27 was partitioned into eight exact residues to keep peak
memory bounded. The other cases ran to their exact terminal rows.
The independent character replay checked every emitted pin.
Full signed group re-expansion also covered every legacy quota-two
pin from the original residue-0/128 pilot: the union of both
search outputs is 61,943 distinct signed supports. Both optimized
and plain opposite replays agreed in all 16 shards for each quota.
The plain replay disables the six optional pruning flags and is
not independent of the opposite-side mathematical reduction.

### Reproduction

Use the earlier count-twelve replay setup with the centered base and
opposite solver from the established archive. Strip file prefixes
from the new scripts. Compile the packed and shear variants, the
fixed-pair solver and `AuditK12SignedOrbitCoverage.cpp` with C++20.
The earlier replay explains the plain opposite variant:
retain `weightedMeanQuota=true;`, disable the six optional flags,
and compile as `TransverseOppositePlain`.

1. Recreate the two quota-one baseline/same-residue controls,
   then run the existing unfiltered and descending shear shard
   drivers. For the published bank, select unfiltered shards
   0–8 and shear shards 9–15; keep any additionally computed
   unfiltered shards in a different directory. Run
   `bash run-k12-q1-mixed.sh`.
2. Generate the signed zero-pair atlas and the older quota-two
   residue-0/128 baseline (mask 4) as in the fixed-pair report.
   Run `bash run-k12-q2-fixed.sh $(seq 0 57)` and
   `bash run-k12-q2-final.sh`.
3. The attached terminal ledgers, direct checks, and orbit checks
   record the observed results. To replay only the opposite
   stage, decode the bank for a quota by base64-decoding each
   numbered part, concatenating them in order, then using
   `xz -dc`. Pass that bank to the opposite checker with
   `W14_TOTAL=18` and arguments `12 82 6 i 16 <base> 8` for
   `i=0,…,15`.

| Bank | XZ SHA-256 | Decompressed SHA-256 |
|---|---|---|
| q=1 | `5a19d74366ca444041997a8e09862cb1da82d44c079e65cd8622b5ff2f4bfeb6` | `0a1603f6a006e144dadab2f09652772be3095dcabd8a7c47bb3bfa406364f239` |
| q=2 | `975d427c8682cddba884851c7c9bec09d3873b90125d9f0cfc43f62142155481` | `308d106b4864319d30051bc521ee661210e94e3a437b05a9d7ce2aff46fb8948` |
