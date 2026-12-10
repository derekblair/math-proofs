# Product-histogram Lean certificates: b(H(21,3)) = 16, and H(24,3)

These files support the Lean proof of `TokushigeProblem.burningNumber_21` (module
`Mathproofs.Combinatorics.TernaryProductBurning`). The argument is the one in
`../dimension-21/DIM21.md`; here the Lean kernel checks it instead of C++ and Node. The same
certificates for `H(24,3)` (`../dimension-24/DIM24.md`) are described at the end.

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
  `|S| = ∏ multinomial(m_K)`, the profile is blocked. This is the case `S = inS` of
  `ProductHist.blocked_of_testSet`, which accepts any test set that misses the first three
  balls. The histograms are the field `m` of the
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
  (`certOK_sound`), shards, and the final criterion `no_cover_of_certs`. A certificate
  `assumed j` names entry `j` of the environment's assumed profiles; `no_cover_of_certs` takes
  their blocking as a hypothesis. The instance for `n = 21` has none.

`generate_product.py` writes the instance for `n = 21` (`L = 15`, packing base `2^36`):

| Module | Contents |
|---|---|
| `TernaryProductBanks21A`–`G` | 34 banks, `BankFor` from `bankRowOK` shards (1,553,053 `pickZ` iterations) |
| `TernaryProductTable21` | 251 shapes (block histograms and 12 tail bounds each) and the environment `env21`; data only |
| `TernaryProductShapes21A`–`H` | `ShapeSound` for every shape |
| `TernaryProductRows21A`–`U` | the 12,650 certificates in 170 shards; each shard proves a segment (`LeavesSeg`, `CellsSeg` or `RowsSeg`) that mentions no certificate |
| `TernaryProductRows21` | joins the segments: `ProductCheck.H21.no_cover_15 : ¬ HasHammingBurningCover 21 15` |

## H(24,3)

The instance for `n = 24` (`L = 17`, packing base `2^40`) reads
`../dimension-24/H24-CERT.tsv.gz`. Of the 20,475 profiles, 4,681 pass the volume test (the
fourteen later balls hold 70,840,520,254 words) and the 14,342 ordinary rows of the
certificate pass the product test with their field `m`. The certificate's bounds (`exact` or
`envelope`) are not used: every shape bound is an exact maximum, checked by `shapeOK`. The
other 1,452 rows are *mixed* (field `cut` nonzero): their test set has a joint block over
several column types, which `ProductCheck` does not cover. They are the assumed profiles
`ProductCheck.H24.mixed24`, so the result is
`ProductCheck.H24.no_cover_17 : (∀ p ∈ mixed24, Blocked 24 17 p) → ¬ HasHammingBurningCover 24 17`.

| Module | Contents |
|---|---|
| `TernaryProductBanks24A`–`L` | 39 banks (3,524,828 `pickZ` iterations) |
| `TernaryProductTable24` | 385 shapes (14 tail bounds each), the 1,452 assumed profiles `mixed24` and `env24`; data only |
| `TernaryProductShapes24A`–`W` | `ShapeSound` for every shape |
| `TernaryProductRows24A`–`K` | the 20,475 certificates in 69 shards |
| `TernaryProductRows24` | `ProductCheck.H24.no_cover_17` |

## Regenerating

Run `python3 generate_product.py <repo>/lean` to regenerate both instances (about 4 min;
`--stats` prints the plan only). The script
only produces data and chooses how the check is cut into pieces; it reuses `outside_three`
from `../two-centre-lean/generate_rows.py` to confirm that every profile outside the pull
request's certificate passes the volume test. Lean checks every piece; a wrong choice makes
the build fail or run slowly, it cannot make it prove anything false.
