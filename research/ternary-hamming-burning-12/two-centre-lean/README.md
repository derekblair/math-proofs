# Two-centre Lean certificates: b(H(15,3)) = 12 and b(H(18,3)) = 14

These files support the Lean proofs of `TokushigeProblem.burningNumber_15` and
`TokushigeProblem.burningNumber_18` (module `Mathproofs.Combinatorics.TernaryTwoCentreBurning`).
The argument is the one in `../dimension-15/PROOF.md` and `../dimension-18/PROOF.md`; here it
is checked by the Lean kernel instead of C++ and Python.

## The argument

A burning sequence of length `L` in `H(n,3)` has balls of radii `L-1, …, 0`. Write `U` for
the number of words outside the first three balls, and `A` and `B` for those of them that
are also outside ball 4 (radius `L-4`) and ball 5 (radius `L-5`). Ball 4 covers at most
`U - A` of the words outside the first three balls, ball 5 at most `U - B`, and balls
`6, …, L` at most their total volume `T`. A cover therefore needs `A + B ≤ U + T`. It also
needs `U` to be at most the volume of balls `4, …, L`.

* Symbols are relabelled column by column, which normalizes the first three centres to the
  column types `aaa, aab, aba, abb, abc`. `U` depends only on their multiplicities, a
  *profile* summing to `n`.
* On an `aab`, `aba` or `abb` column, moving the fourth centre to the symbol that the first
  three do not use never increases `A`; on an `aaa` column, any symbol other than `a` is
  best. Both follow from supermodularity of box counts. Afterwards `A` depends only on the
  profile and on the histogram `h` of the fourth centre's symbols on the `abc` columns.
  The same holds for `B` and the fifth centre.
* Lean module `TernaryTwoCentreReduction`: if every profile either has `U` above the volume
  of balls `4, …, L`, or has `U + T < A(h) + B(h')` for all `abc` histograms `h, h'`, then
  `H(n,3)` has no burning sequence of length `L` (`TwoCentre.no_cover_of_two_centre_bound`).
* Lean module `TernaryTwoCentreCheck`: `U`, `A(h)` and `B(h)` are computed exactly by the
  packed big-integer dynamic program of `TernaryPackedBox`, and the minima over `h` by a
  fold. Boolean shard checks and their soundness give `TwoCentre.no_cover_of_rows`.

Every profile is checked: 3,876 for `n = 15` (`L = 11`) and 7,315 for `n = 18` (`L = 13`).
The volume test excludes all but 159 and 1,443 of them; these *survivors* are the same
counts as in the pull request's `dimension-15` and `dimension-18` proofs.

| n | L | volume of balls 4..L | T = volume of balls 6..L | survivors |
|---|---|---|---|---|
| 15 | 11 | 1,860,906 | 152,532 | 159 |
| 18 | 13 | 65,985,902 | 7,504,604 | 1,443 |

## Files

* `generate_rows.py` writes `TernaryTwoCentreRows{15,18}{A,…}.lean` (the shards) and
  `TernaryTwoCentreRows{15,18}.lean` (the assembly). It computes `U` for every profile with
  its own dynamic program, only to estimate the kernel's cost of each shard. The script only
  decides how the finite check is cut into kernel-sized pieces. Lean checks every piece, so
  a wrong cut fails the build; it cannot make the build prove something false.
* `two_centre_reference.py` is an independent dense numpy dynamic program for `U`, `min A`
  and `min B`. It shares no code with the Lean evaluator. It reproduces the survivor counts
  and finds no profile that the criterion fails to exclude. Values that both computations
  agree on (the Lean side is checked with `decide +kernel`):

  | n | L | profile (aaa,aab,aba,abb,abc) | U | min A | min B | A + B − U |
  |---|---|---|---|---|---|---|
  | 15 | 11 | (0,0,0,0,15) | 630,630 | 548,520 | 601,860 | 519,750 |
  | 15 | 11 | (0,1,2,3,9) | 1,615,698 | 1,089,452 | 1,394,727 | 868,481 |
  | 18 | 13 | (0,0,0,0,18) | 14,702,688 | 12,532,212 | 13,823,532 | 11,653,056 |
  | 18 | 13 | (1,1,1,2,13) | 41,957,916 | 29,912,238 | 36,399,636 | 24,353,958 |

  The first and third rows are the tightest profiles; their `A + B − U` values are the
  residues 519,750 and 11,653,056 reported in `../dimension-15/PROOF.md` and
  `../dimension-18/PROOF.md`. Usage: `python3 two_centre_reference.py 15 11` (all profiles)
  or `python3 two_centre_reference.py 15 11 0,0,0,0,15` (one profile).

## Where the criterion stops

For `n = 21` and `n = 24` the pull request's own `dimension-21/DIM21.md` and
`dimension-24/DIM24.md` need product-histogram certificates for most surviving profiles:
separately maximized later balls do not exclude them. Dimension 21 is now proved in Lean
that way (`../product-histogram-lean/`, `TokushigeProblem.burningNumber_21`). The lower bound
for `n = 24` is not proved in Lean; `TokushigeProblem.sixBurningNumbers_iff_remaining24`
states the remaining gap exactly.

## Regenerating

```
python3 research/ternary-hamming-burning-12/two-centre-lean/generate_rows.py lean
```

The output is deterministic. A shard's cost is estimated as its number of profiles plus
`2 · C(d+3, 3)` for each survivor with `d` columns of type `abc`, which counts the packed
states that `minFour` evaluates. Shard budgets of 10,000 (`n = 15`) and 6,000 (`n = 18`)
keep each kernel check to about half a gigabyte above the import baseline. Resident memory
also grows with a module's total cost, so modules are capped at 100,000 and 80,000 cost
units, with each module importing the previous one. Every certificate module then peaks
at most 2,909 MiB on bakkie.
