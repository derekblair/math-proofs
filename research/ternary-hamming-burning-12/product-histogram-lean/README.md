# Product-histogram Lean certificates: b(H(21,3)) = 16 and b(H(24,3)) = 18

These files support the Lean proofs of `TokushigeProblem.burningNumber_21` and
`TokushigeProblem.burningNumber_24` (module `Mathproofs.Combinatorics.TernaryProductBurning`).
The arguments are those in `../dimension-21/DIM21.md` and `../dimension-24/DIM24.md`; here the
Lean kernel checks them instead of C++ and Node. `H(24,3)` also needs the mixed test, described
at the end.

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
`envelope`) are not used: the generator sets every shape bound to the exact maximum, and
`shapeOK` checks that it is an upper bound. The
other 1,452 rows are *mixed* (field `cut` nonzero). `ProductCheck` treats them as assumed
profiles, `ProductCheck.H24.mixed24`, so it gives
`ProductCheck.H24.no_cover_17 : (∀ p ∈ mixed24, Blocked 24 17 p) → ¬ HasHammingBurningCover 24 17`,
and `ProductCheck.H24.mixed24_blocked` discharges the hypothesis with the mixed test.

### The mixed test

`TernaryProductMixed` (namespace `ProductMixed`). A mixed row splits the nonzero column types
into *large* types, whose histograms are fixed (field `m`), and *small* types: type `k` with
`x_k > 0` is small when bit `k` of `cut - 32` is set if `cut ≥ 32`, and when `x_k ≤ cut`
otherwise. The test set `S` is the union, over all *joint histograms* of the small types, of
the product sets with the fixed histograms on the large types and the joint histogram on the
small ones. A joint histogram is admissible when the agreements with the first three centres
(`use`), added to those of the large blocks, stay within the caps `n - L`, `n - L + 1`,
`n - L + 2`; then `S` misses the first three balls. `jointList` enumerates the admissible joint
histograms without repetition, so the product sets are disjoint and
`|S| = ∏_large multinomial(m_K) · Σ_joint ∏_small multinomial(m_K)`. A further centre meets
`S` in a ball in a tail of the convolution of the large blocks' distributions with the *joint
distribution* `Σ_joint ∗_small distL (m_K) (h_K)`. If the largest such tails for the later
balls sum to less than `|S|`, the profile is blocked (`blocked_of_mixedFit`, through
`ProductHist.blocked_of_testSet`).

* `jointSum` evaluates a packed joint distribution from one row per small type of a *table*
  (`distRow B p h`: the packed `distL x h` for every histogram `x` of size `p`), recursing
  through the small types and skipping histograms that break the caps (`jointSum_distRow`).
  `table_eq` checks a table row by row (`tableRowsOK`).
* A *joint bank* contains the packed joint distribution for every choice of centre histograms
  on the small types (`JointBankFor`). `jointBankFor_of_checks` checks it by one `jointSum`
  per choice of table rows (`allChoices`), together with `validOK` and the mass `τ`.
* A *mixed shape* (`MixedShape`) lists the large blocks' histograms, the joint block (types,
  sizes and caps) and its position in the staged product, and the tail bounds.
  `mixedSound_of_banks` gets `MixedSound` from `shapeOK` over the large banks with the joint
  bank inserted.
* `mixedCertsOK` checks, for every mixed profile, that its large types (with the small types, a
  permutation of the five types), sizes and caps match its shape, and `blocked_of_mixedCerts`
  concludes. `mixedUpTo_seg` joins segments of 300 certificates: one kernel evaluation over all
  1,452 peaked at 6.7 GB.

| Module | Contents |
|---|---|
| `TernaryProductBanks24A`–`L` | 47 banks (3,598,757 `pickZ` iterations), 8 of them used only by mixed shapes |
| `TernaryProductTable24` | 385 shapes (14 tail bounds each), the 1,452 mixed profiles `mixed24` and `env24`; data only |
| `TernaryProductShapes24A`–`W` | `ShapeSound` for every shape |
| `TernaryProductRows24A`–`K` | the 20,475 certificates in 69 shards |
| `TernaryProductRows24` | `ProductCheck.H24.no_cover_17` |
| `TernaryProductJointTables24` | tables for the small block sizes 1, 2, 3, 4, 5 and 7 (75,657 `pickZ` iterations) |
| `TernaryProductJointBanks24A`–`F` | 399 joint banks (33,869 entries), checked by 66,732 runs of `jointSum` in all |
| `TernaryProductMixedTable24` | 983 mixed shapes and the certificates `mixedCerts24`; data only |
| `TernaryProductMixedShapes24A`–`AC` | `MixedSound` for every mixed shape |
| `TernaryProductMixed24` | the certificates in 5 segments; `ProductCheck.H24.mixed24_blocked` |

`TernaryProductBurning` combines `no_cover_17` and `mixed24_blocked` into
`TokushigeProblem.burningNumber_24` and proves `TokushigeProblem.sixBurningNumbers`.

## Regenerating

Run `python3 generate_product.py <repo>/lean` to regenerate both instances (about 6 min, almost
all of it for the joint banks and mixed shapes of `n = 24`; `--stats` prints the plan only, and
`python3 generate_product.py <repo>/lean 24` regenerates one instance). The script
only produces data and chooses how the check is cut into pieces; it reuses `outside_three`
from `../two-centre-lean/generate_rows.py` to confirm that every profile outside the pull
request's certificate passes the volume test. Lean checks every piece; a wrong choice makes
the build fail or run slowly, it cannot make it prove anything false.
