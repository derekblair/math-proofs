# Tokushige's problem for k = 7: Lean certificates for the accepted shapes

These files support two Lean theorems in `Mathproofs.Combinatorics.TernaryTokushige7`:

* `Tokushige7.statement7_accepted`: Tokushige's statement for `n = 22` holds for every
  centre sequence whose first three centres have a profile of one of the 281 accepted shapes,
  which are all the shapes of `GOOD-BALANCED-SHAPES.tsv`.
* `Tokushige7.statement7_iff_remaining`: `TokushigeProblem.Statement 7` is equivalent to
  `Tokushige7.Remaining7`, the same statement for the sequences whose shape is not accepted.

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
