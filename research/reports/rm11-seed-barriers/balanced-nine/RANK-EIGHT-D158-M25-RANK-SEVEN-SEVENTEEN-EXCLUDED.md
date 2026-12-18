# Rank-seven short-side count 17 is excluded in the 25-point branch

For affine rank eight, weight 136 and half-distance 158, exact
computation finds no rank-seven signed chart of short-side count 17 in
the 25-point minimum-cut-eight branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
This is a restricted computation under the existing written reduction,
not a Lean certificate and not a solution of the full problem. The
count-13 and count-15 rank-seven cases remain open.

## Coverage

The recorded capacity and paired-moment screen leaves 546 raw slots.
A fresh orbit replay reproduced the 40 normalized representatives
under the order-5,040 chart stabilizer byte-for-byte. The
[coverage ledger](m25-r7-k17-complete-coverage.tsv) assigns one
terminal computation to each representative: eight direct zero-pin
receipts and 32 exact exclusions with separate reports. All eight
direct receipts matched a fresh replay; see the
[recorded output](m25-r7-k17-direct-replay.log).

## Last representative

The remaining tuple was `(q,p,a,z,h)=(0,9,0,79,0)`. The rooted
enumeration visited 1,818,988 nodes and attained 12,972 inactive rows,
which reduce to 284 orbits under the order-240 stabilizer. Two disjoint
runs covered representative indexes 0–141 and 142–283. The audits
validated 174,458 shard seals and 178,511,196 exact lift branch
indexes. The ranges produced 38,666 and 24,761 pins, respectively.
The independent checker recounted all 63,427 quota-zero calls and
checked 256 direct Walsh transforms. Both implementations rejected
all 63,427 calls; neither found a survivor.

## Replay

Concatenate [part 0](m25-r7-k17-complete-part-00),
[part 1](m25-r7-k17-complete-part-01), and
[part 2](m25-r7-k17-complete-part-02), then base64-decode.
The gzip SHA-256 is
`a61012b2d0cdd8d19bb96db0f8c1d6c7bd6579dfee8c12fe612698c7c79d7e90`.
After extraction run `bash coverage/replay-direct.sh` for normalization
and the eight direct cases, or `bash repro/replay.sh` for the final
representative. The latter regenerates all shards using the streaming
path; it may take considerable time. All live computations and audits
described above reached their terminal results. The full last-case
replay has not yet been repeated from the extracted archive.
