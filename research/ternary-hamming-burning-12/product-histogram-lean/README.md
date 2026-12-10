# Product-histogram Lean certificates: b(H(21,3)) = 16

These files support the Lean proof of `TokushigeProblem.burningNumber_21` (module
`Mathproofs.Combinatorics.TernaryProductBurning`). The argument is the one in
`../dimension-21/DIM21.md`; here the Lean kernel checks it instead of C++ and Node.

## The argument

A burning sequence of length `L = 15` in `H(21,3)` has balls of radii `14, …, 0`. Relabel the
symbols column by column so that the first three centres read `aaa, aab, aba, abb, abc`; their
multiplicities form a *profile* `p = (x, a, b, c, d)` with sum 21. All 12,650 profiles are
*blocked*: whatever the first three centres with profile `p` and whatever the remaining
centres, some word escapes every ball (`TwoCentre.Blocked`). `TwoCentre.no_cover_of_blocked`
turns this into `¬ HasHammingBurningCover 21 15`. Each profile is blocked by one of three tests.

* **Volume** (6,213 profiles, `TwoCentre.blocked_of_volume`). More words lie outside the first
  three balls than the twelve later balls hold (2,205,260,442).
* **Separate** (421 profiles, `TwoCentre.blocked_of_separate`). Balls 4 to 7 are taken one at a
  time, with the worst further centre for each (the reduction of `TernaryTwoCentreReduction`),
  and balls 8 to 15 by volume (24,224,718).
* **Product** (6,016 profiles, `ProductHist.blocked_of_product`). Fix a symbol histogram `m_K`
  for each column type `K`, and let `S` be the words whose relabelled letters on the columns of
  type `K` have counts `m_K`. When the histograms respect the caps of the first three balls,
  `S` misses those balls (`agree_first_three`). A further centre meets `S` in a ball in
  exactly a tail of the convolution of the block agreement distributions
  `distL (m_K) (h_K)`, where `h_K` is the centre's histogram on the columns of type `K`
  (`count_S_ball`). If the largest such tails for balls 4 to 15 sum to less than
  `|S| = ∏ multinomial(m_K)`, the profile is blocked. The histograms are the field `m` of the
  pull request's certificate `../dimension-21/H21-CERT.tsv.gz.b64`; nothing else in it is used.

## How the kernel checks it

* `TernaryPackedConvolution`: distributions are packed as base-`2^36` numbers, so that
  convolution is multiplication and a tail is `(x / B^t) % (B - 1)` (`ptail_enc`). A *shape* is a
  list of block histograms. `shapeOK` multiplies the banks of the blocks stage by stage, with a
  greedy dominance prune before each multiplication (a product dominated in every tail cannot
  set a maximum), and compares the final tails with the claimed bounds (`shapeOK_sound`).
* `TernaryBlockDistribution`: `distP` computes the packed `distL m h` directly from the
  contingency tables (`distP_eq`); a *bank* for `m` contains `distP m h` for every centre
  histogram `h` (`BankFor`, checked by `bankRowOK`) and only packs distributions of mass
  `multinomial(m)` (`validOK`). `distL_sum`: a block distribution has mass `multinomial(m)`.
* `TernaryProductCheck`: certificates (`Cert`), their checks (`certOK`) and soundness
  (`certOK_sound`), shards, and the final criterion `no_cover_of_certs`.

`generate_product.py` writes the instance for `n = 21`:

| Module | Contents |
|---|---|
| `TernaryProductBanks21A`–`G` | 34 banks, `BankFor` from `bankRowOK` shards (1,553,053 `pickZ` iterations) |
| `TernaryProductTable21` | 251 shapes (block histograms and 12 tail bounds each) and the environment `env21`; data only |
| `TernaryProductShapes21A`–`H` | `ShapeSound` for every shape |
| `TernaryProductRows21A`–`U` | the 12,650 certificates in 170 shards; each shard proves a segment (`LeavesSeg`, `CellsSeg` or `RowsSeg`) that mentions no certificate |
| `TernaryProductRows21` | joins the segments: `ProductCheck.H21.no_cover_15 : ¬ HasHammingBurningCover 21 15` |

Run `python3 generate_product.py <repo>/lean` to regenerate them (about 40 s). The script
only produces data and chooses how the check is cut into pieces; it reuses `outside_three`
from `../two-centre-lean/generate_rows.py` to confirm that every profile outside the pull
request's certificate passes the volume test. Lean checks every piece; a wrong choice makes
the build fail or run slowly, it cannot make it prove anything false.
