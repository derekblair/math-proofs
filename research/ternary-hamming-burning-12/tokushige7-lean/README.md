# Tokushige's problem for k = 7: Lean certificates

These files support three Lean theorems about Tokushige's statement for `n = 22`:

* `Tokushige7.statement7_accepted` (`TernaryTokushige7`): the statement holds for every
  centre sequence whose first three centres have a profile of one of the 281 accepted shapes,
  which are all the shapes of `GOOD-BALANCED-SHAPES.tsv`.
* `Tokushige7.statement7_iff_remaining` (`TernaryTokushige7`): `TokushigeProblem.Statement 7`
  is equivalent to `Tokushige7.Remaining7`, the same statement for the sequences whose shape is
  not accepted (4,410,270 of the 5,852,925 profiles).
* `Tokushige7.statement7_iff_residual` (`TernaryTokushige7Residual`): `Statement 7` is
  equivalent to `Tokushige7.Residual7`, the same statement for the sequences whose profile is
  one of 2,444 explicit profiles (`Tokushige7Walk.residual7`). See
  [Coalesced blocks, symmetry and the residual profiles](#coalesced-blocks-symmetry-and-the-residual-profiles).

This is a partial result. Statement 7 itself is not proved. The argument is the balanced-slice
test of `../method-limits/problem12-k7/balanced-profiles/GOOD-PROFILES.md`; here the Lean
kernel checks it instead of Node and C++.

## The argument

Number the centres `u₀, …, u₂₁` from `0`, so that centre `j` has Tokushige's index `j + 1`.
Put `vⱼ = uⱼ − u₀`. Column `x` has the *type* `3·v₁[x] + v₂[x] ∈ {0, …, 8}`. The *profile*
counts the columns of each type (`TokushigeProduct.profile`). Its *shape* is the sorted list of
its nonzero entries (`Tokushige7.shapeOf`).

1. **The first three centres.** `TernaryPhaseBridge.balanced_prefix_all_k` (already in the
   repository) gives, for every profile, symbol counts on each type that differ by at most one
   (*balanced*) and keep every word of the product set `S` good for the centres of index 1, 2
   and 3. `S` is the set of words `u₀ + w'` where, on the columns of each type, `w'` has those
   counts (`TokushigeProduct.agree_band`).
2. **Counting bad words.** For a later centre, the words of `S` that are bad for it are counted
   by a two-sided window of the convolution, over the nine types, of the block agreement
   distributions `distL (m t) hₜ` (`TokushigeProduct.count_bad`). The centre of index
   `i = 4, …, 14` has the window `(8 − i, 8 + i)`: a word is bad for it when some colour count
   is below `8 − i` or at least `8 + i`. The centres of index 15 to 22 are good for every word
   (`goodColor_late`).
3. **Union bound.** If the bad counts of the centres of index 4 to 14 are at most
   `β₄, …, β₁₄` for each of the three shifts and `3 · Σ β < |S|`, some word is good for every
   centre (`TokushigeProduct.exists_good_word`).
4. **Certificates.** The bounds depend only on the shape, not on the order of the types or on
   the further centres. A certificate (`Tokushige7.Cert`) gives the bounds for one shape, and
   `certOK` checks them by one kernel evaluation over every centre histogram and every balanced
   orientation (`cert_sound`).

## How the kernel checks a certificate

* `TernaryPackedWindows`: distributions are packed as base-`2^36` numbers, so that
  convolution is multiplication. `windowsOK` multiplies the banks of the blocks stage by stage.
  Before each multiplication it keeps only the entries a bit mask marks. For every other entry
  the certificate gives a path to a kept entry, in a lookup tree built from the kept entries.
  The kept entry must dominate it in every window that is still needed: its window has to be
  at least as large for every shift that the remaining blocks can cause (`domW`, `Closed`). The
  kernel checks only these dominations; it does not search. At the end every product must meet
  the bounds (`winVal_le_of_windowsOK`).
* `TernaryBlockProduct`: the word-level counting for blocks with any labels, shared with
  `TernaryProductHistogram` (the five column types of `n = 21`).
* `TernaryTokushige7Check`: banks (`BankFacts`, from `bankRowOK` of `TernaryBlockDistribution`
  and `validOK`; `bankPartOK_of_rows` assembles the check of one balanced orientation from row
  shards), certificates (`Cert`, `certOK`), the matching of sorted types to banks
  (`cert_windows`) and `statement7_of_certs`.

`generate_tokushige7.py` writes the instance:

| Module | Contents |
|---|---|
| `TernaryTokushige7Banks` | `bankOf7`: banks for block sizes 1 to 22 (all balanced orientations, all centre histograms); data only |
| `TernaryTokushige7BankChecksA`–`H` | the bank checks (3,663,443 `pickZ` iterations): every balanced orientation row by row, in shards of at most 40,000 iterations (`bankRowsUpTo_shard`, then `bankPartOK_of_rows`), and the masses (`bankMassOK`); eight independent parts of about equal kernel cost |
| `TernaryTokushige7BankFacts` | `BankFacts bankOf7 s` for `s = 1, …, 22` (`bankFacts_of_checks`) and `bankFacts_all` |
| `TernaryTokushige7ShapesA`–`J` | 281 certificates, `certOK bankOf7 c = true` for each by `decide +kernel`; cut into ten runs of about equal kernel cost |
| `TernaryTokushige7Accepted` | `accepted7`, `accepted7_ok` and the list `acceptedShapes7` |

The certificates contain 287,395 products and 4,800,354 witness window comparisons in total.
The row shards bound the memory of the bank checks: a kernel evaluation's memory grows with
its length, and checking one orientation of size 22 (376,740 iterations) in a single
evaluation peaked at 12 GB, against under 3 GB per module with shards.
Run `python3 generate_tokushige7.py <repo>/lean` to regenerate the modules (about 7 s, needs
numpy), or `python3 generate_tokushige7.py --stats` for the costs. The script only produces
data and chooses the block order and the pruning. Lean checks every piece; a wrong choice makes
the build fail, it cannot make it prove anything false.

## Coverage

`GOOD-BALANCED-SHAPES.tsv` lists 281 shapes, and all of them are accepted. Until
math-formalize3-296 the banks stopped at block size 16 and the 16 shapes with a part between
17 and 22 (7,929 profiles) were left in `Remaining7`; their banks cost 3,085,657 of the
3,663,443 `pickZ` iterations.

`count_profiles.py` enumerates all 5,852,925 profiles of size 22 directly (about 5 s):

```
$ python3 count_profiles.py <repo>/lean/Mathproofs/Combinatorics/TernaryTokushige7Accepted.lean \
    ../method-limits/problem12-k7/balanced-profiles/GOOD-BALANCED-SHAPES.tsv
accepted shapes 281 tsv shapes 281 accepted subset of tsv True
profiles 5852925 covered by accepted 1442655 covered by tsv 1442655 uncovered 4410270
```

So `statement7_accepted` covers 1,442,655 profiles. The 4,410,270 others are exactly the
centre sequences of `Remaining7`. These counts are of ordered profiles, without further
symmetry reduction; Lean does not prove the counts, only the statements above.

## Coalesced blocks, symmetry and the residual profiles

math-formalize3r-296 shrinks the gap from `Remaining7` to an explicit list of 2,444 profiles:

```lean
theorem Tokushige7.statement7_iff_residual : Statement 7 ↔ Residual7

theorem Tokushige7.statement7_of_not_residual (u : Fin 22 → Word) (hu : ∀ j, (u j).length = 22)
    (h : ∀ (d₁ d₂ : Digit) (s : Bool),
      (List.finRange 9).map (fun t => profile (u 0) (u 1) (u 2)
        (transType (negDigit d₁) (negDigit d₂) (if s then negType t else t))) ∉ residual7) :
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1)
```

The second theorem is the unconditional form: Statement 7 holds for a centre sequence unless one
of the 18 images of its profile under the symmetries of step 2 below is in `residual7`.

`Residual7` is `Statement 7` for the centre sequences whose first three centres have one of the
profiles in `Tokushige7Walk.residual7` (2,444 entries, `residual7_length`). The proof has three
steps.

1. **Coalescing** (`TernaryTokushigeBlocks`; `Tokushige7.statement7_of_blocks` in
   `TernaryTokushige7Check`). A labelling `β : Fin 9 → Fin 9` merges types into blocks. The
   product set then prescribes balanced symbol counts on each block instead of on each type:
   `balVec p φ` has `p / 3` of each symbol and one more of the `p % 3` symbols
   `φ, φ + 1, …` (mod 3). The later centres see only the block sizes, so the accepted certificate
   of the block shape applies unchanged (`TokushigeBlocks.exists_good_word_blocks`). On a merged
   block the agreements with the first three centres are no longer constant. They lie between
   `Σ_c (h_c + m_c − p)` and `Σ_c min(h_c, m_c)` (`agree_bounds`). `FirstBands 7 n β m` asks
   that, for centre `j = 0, 1, 2` and each shift `d`, the lower bounds summed over the blocks
   are at least `7 − j` and the upper bounds at most `8 + j`. Then every word of the product
   set is good for the first three centres (`first_three_blocks`).
2. **Symmetry** (`TernaryTokushigeSymmetry`). Adding a constant to `u₁` or to `u₂`, or negating
   every centre, permutes the nine types and keeps a centre sequence solvable
   (`profile_shift`, `profile_neg`, `solvable_of_shiftAll`, `solvable_of_negAll`). Every profile
   can be moved into normal form (`exists_normal_form`; `NormalForm`): type `0` has a largest
   count, and `(n₁, n₃, n₄, n₅)` is lexicographically at least `(n₂, n₆, n₈, n₇)`.
   `Tokushige7.statement7_iff_uncertified` (`TernaryTokushige7Coalesced`) combines the two
   steps: `Statement 7` is equivalent to `Uncertified7`, the statement for the centre sequences
   whose profile is in normal form and not certified. A profile is certified (`Certified7`) if
   its shape is accepted or some coalescing as in step 1 has an accepted block shape and its
   first three bands hold.
3. **The walk** (`TernaryTokushigeBlockCheck`, `TernaryTokushige7Walk` and the generated
   modules). The kernel enumerates the 379,559 normal-form profiles of size 22 and reads one code
   for each: an accepted shape (`shapeOK`, by index in a search tree of `acceptedShapes7`), a
   coalescing (`coal`: labels, merged labels and phases, checked by `TokushigeBlockCheck.bands`),
   or `0` for a profile in `residual7` (`resOK`, by its key `key9` in a search tree of the
   residual profiles). `TokushigeBlockCheck.bands_sound` turns a passing `bands`
   into `FirstBands`, and `Tokushige7Walk.good_of_normalForm` turns a passing walk over all
   447 prefixes `(n₀, n₁, n₂)` (`enumPre`) into: every profile in normal form is certified or in
   `residual7`.

`TokushigeBlockCheck` evaluates the block sizes, agreement bounds and bands with `Nat` and `Bool`
recursors only, from the profile packed in base 32 and the labels packed in base 9, so that
the kernel reduces them quickly. Its lemmas (`blockSize_eq`, `lo_eq`, `hi_eq`) identify each of
them with the definitions of `TokushigeBlocks`.

**The codes.** `nfcert.cpp` walks the normal-form profiles in the kernel walk's order. For each
it tries the profile's own shape, then every partition of the occupied types into blocks and
every phase of each block, and keeps a passing certificate with the fewest columns in merged
blocks:

| Normal-form profiles | Count |
|---|---|
| accepted shape | 92,485 |
| coalescing | 284,630 |
| no certificate found: `residual7` | 2,444 |
| total | 379,559 |

The search found no certificate of either kind for the 2,444 residual profiles. Lean does not
check that: it proves only that every other normal-form profile has one.
- The residual profiles have 62 distinct shapes, all with 6 to 9 parts, and none of them is
  accepted. The statement probes of `VERIFY-296.md` §14 check this in the kernel.
- Under the 18 symmetries of step 2 they form 1,938 orbits. These orbits contain 34,326 of the
  5,852,925 profiles (a count made outside Lean). Every profile outside them is covered by
  `statement7_of_not_residual`.

**Generated modules** (`generate_tokushige7_walk.py`):

| Module | Contents |
|---|---|
| `TernaryTokushige7WalkData` | two balanced search trees: `shapeT`, the accepted shapes by index (`shapeT_vals`, by `decide +kernel`), and `residualT`, the residual profiles by `key9`; `residual7 := residualT.vals` (`residual7_length`). Each tree is cut into literals of at most 255 entries (`shapeT_0`, `shapeT_1`, `residualT_0`–`residualT_15`) |
| `TernaryTokushige7Segs01`–`33` | per prefix the codes and `segR … = some []` by `decide +kernel`, one evaluation per range of `n₃`; then `PrefixGood residual7 n₀ n₁ n₂` |
| `TernaryTokushige7SegsAll` | `enumPre_eq` (the prefix lists of the 33 modules, in order) and `allPrefixGood` |

There are 561 kernel evaluations. A range of `n₃` holds at most 2,000 profiles unless a single
value of `n₃` has more; the largest holds 2,030. Memory per evaluation grows with its length.

Both lookups use balanced search trees: a lookup visits at most 9 nodes of `shapeT` and at most
12 of `residualT`. A first version scanned the list `residual7` for each residual profile. The kernel's
reduction of such a scan nests one level deeper per entry. The evaluations whose residual
profiles lay at positions 1,562–1,895 of the list (`TernaryTokushige7Segs06`) failed with
`(kernel) deep recursion detected`; those at positions up to 1,561 had passed. The elaborator
has a similar limit: a single tree literal of 12 levels exceeded its maximum recursion depth,
so every tree is cut into literals of at most 255 entries (8 levels).

**Regenerating.** From this directory, with `<lean>` the repository's `lean` directory:

```
$ python3 generate_tokushige7_walk.py order <lean>       # accepted_order.txt (281 shapes)
$ g++ -O2 -o nfcert nfcert.cpp
$ ./nfcert accepted_order.txt nfcerts.tsv                # about 6 minutes
accepted 281
NF 379559 identity 92485 coalesced 284630 residual 2444
$ python3 generate_tokushige7_walk.py lean <lean> nfcerts.tsv
379559 normal-form profiles: 92485 identity, 284630 coalesced, 2444 residual; 447 prefixes
33 modules, 561 kernel evaluations (largest 2030 profiles)
```

`nfcerts.tsv` (379,559 lines, 18 MB) is not committed. Two runs gave byte-identical files. The script
only produces data and chooses how the walk is cut. Lean checks every piece: wrong data makes
the build fail, it cannot make the build prove anything false.
