# Four-ball Lean certificates: b(H(20,3)) = 15 and b(H(23,3)) = 17

These files support the Lean proofs of `TokushigeProblem.burningNumber_20` and
`TokushigeProblem.burningNumber_23` (module `Mathproofs.Combinatorics.TernaryFourBallBurning`).

## The argument

A burning sequence of length `L` in `H(n,3)` has balls of radii `L-1, …, 0`. Write `U4` for
the number of words outside the first four balls. Those words must fit into the last
`L-4` balls, so `U4 ≤ Σ_{r<L-4} |B_r|`.

* Symbols are relabelled column by column, which normalizes the four centres.
  Splitting an equal-symbol block of a column never increases `U4`; this is
  supermodularity of box counts. So every column can be replaced by one of six *finest*
  columns, in which the four centre symbols form one pair and two singletons.
* `U4` then depends only on the six multiplicities, a *profile* summing to `n`.
* Lean module `TernaryFourBallReduction`: if every profile has
  `U4 > Σ_{r<L-4} |B_r|`, then `H(n,3)` has no burning sequence of length `L`
  (`FourBall.no_cover_of_fine_bound`).
* Lean module `TernaryPackedBox`: `U4` of a profile is computed exactly by a packed
  big-integer dynamic program (`PackedBox.prun_mass`).
* Lean module `TernaryFourBallCheck`: Boolean shard checks and their soundness
  (`FourBall.no_cover_of_rows`).

Every profile is checked: 53,130 for `n = 20` (`L = 14`, capacity 193,198,450) and
98,280 for `n = 23` (`L = 16`, capacity 7,073,861,382).

## Files

* `generate_rows.py` writes `TernaryFourBallRows{20,23}{A,…}.lean` (the shards) and
  `TernaryFourBallRows{20,23}.lean` (the assembly). The script only decides how the finite
  check is cut into kernel-sized pieces. Lean checks every piece, so a wrong cut fails
  the build; it cannot make the build prove something false.
* `u4_reference.py` is an independent dictionary DP for `U4`. It shares no code with the
  Lean evaluator. Values that both computations agree on:

  | n | L | profile (m12,m13,m23,m14,m24,m34) | U4 |
  |---|---|---|---|
  | 20 | 14 | (0,0,0,7,7,6) | 316,901,060 |
  | 20 | 14 | (1,2,3,5,5,4) | 432,000,816 |
  | 20 | 14 | (20,0,0,0,0,0) | 866,043,750 |
  | 20 | 14 | (0,0,0,20,0,0) | 349,188,840 |
  | 23 | 16 | (0,0,0,8,8,7) | 7,509,452,728 |
  | 23 | 16 | (1,2,3,6,6,5) | 10,262,063,781 |
  | 23 | 16 | (23,0,0,0,0,0) | 21,525,274,914 |
  | 23 | 16 | (4,4,4,4,4,3) | 12,832,216,260 |

  Usage example: `python3 u4_reference.py 20 14 0,0,0,7,7,6`.

## Where the criterion stops

For `n = 15, 18, 21, 24` (`L = 11, 13, 15, 17`), one profile already breaks the hypothesis.
Lean checks these in `TernaryFourBallLimits` (`FourBall.fineBoundFails_*`):

| n | L | profile | U4 | capacity |
|---|---|---|---|---|
| 15 | 11 | (0,0,0,3,6,6) | 560,790 | 594,879 |
| 18 | 13 | (0,0,0,4,7,7) | 12,830,769 | 24,298,533 |
| 21 | 15 | (0,0,0,5,8,8) | 299,535,796 | 900,016,103 |
| 24 | 17 | (0,0,0,6,9,9) | 7,104,973,680 | 31,283,271,005 |

Lower bounds in those dimensions need more than four balls or another argument.
`TokushigeProblem.sixBurningNumbers_iff` states the remaining gap exactly.

## Regenerating

```
python3 research/ternary-hamming-burning-12/four-ball-lean/generate_rows.py lean
```

The output is deterministic. Shard budgets are 2,400 profiles (`n = 20`) and 1,300
(`n = 23`). They keep each kernel check near 1 GB above the import baseline: the kernel
caches about 0.44 MB per profile for `n = 20` and 0.8 MB for `n = 23`.
