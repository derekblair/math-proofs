# Majority-order balance in finite posets

[Paper](../../preprints/majority-chord/paper.pdf) · [Main theorem](../MathProofs/MajorityChord.lean) · [Declaration audit](../MajorityChordAudit.lean) · [Receipt](../../VERIFY-184.md)

**[PROVED]** Import `MathProofs.MajorityChord`. All names below are in the namespace `MajorityChord`. The four conclusions of `headline` give the probability inequality, width-two theorem, exact nine-label certificate and negation of adjacent maximization. The two nine-label conclusions also stand alone as `Nine.witness` and `Nine.failure`.

## Mathematical objects

A strict order is a binary relation on a finite label type, with irreflexivity and transitivity given by `IsStrictOrder`. Many intermediate lemmas work on more general relations. A `Listing` is a duplicate-free list containing every label. `Respects` compares the indices of every related pair. `extensions` filters all permutations independently of the executable counting procedure. `votes r x y` counts the extensions in which $x$ precedes $y$. `share r k` is the rational number $k/N$, where $N$ is the number of extensions. `prob r x y` uses the corresponding vote count.

A `Majority r M` is a listing with a strict win on every comparison in its order. `Majority.respects` proves it is itself a linear extension for an irreflexive relation. The `minority` score is the smaller of the two counts. `Adjacent` requires the next index in $M$, with no wraparound. `HasAdjacentMax` compares the adjacent score against all distinct pairs in either orientation. The predicates `WidthLE2`, `WidthLE3` and `WidthLE4` exclude antichains of sizes three, four and five respectively.

## Proof map

| Paper | Lean declarations | Role |
|---|---|---|
| §1, sample | [Basic](../MathProofs/MajorityChord/Basic.lean) · [Probability](../MathProofs/MajorityChord/Probability.lean) | `mem_extensions`, `votes_add`, `total_pos`, `complementary`, `share_le` and `adjacent_iff` connect the counts to the uniform distribution. |
| Theorem 1 | [Exchange](../MathProofs/MajorityChord/Exchange.lean) · [Probability](../MathProofs/MajorityChord/Probability.lean) | `Blocked.backward`, `Blocked.witness` and `exchange_iff` characterize the failed backward swaps. `sum_exchange` reindexes a sum by exchanging wherever possible. `exchange_bound` counts only failures outside the middle event. `exchange_probability` divides through by $N$. `chord_bound` and `critical_shorter` give the weaker defect and critical cases. |
| Theorem 2 | [Localization](../MathProofs/MajorityChord/Localization.lean) | `shortest_exists` takes any qualifying oriented pair. `Shortest.local_lt`, `.antichain`, `.obstruction` and `.middle_chain` give the strict local deficits, criticality exclusion and width-three chain. A probability threshold $t$ on a single score means at least $\lceil Nt\rceil$ votes. |
| Corollary 3 and loss estimate | [Localization](../MathProofs/MajorityChord/Localization.lean) · [Six](../MathProofs/MajorityChord/Six.lean) | `Majority.best`, `adjacent_of_guard` and `width_two` use a maximum as the threshold. `halve` and `logarithmic_bound` use a count cap $B$ on failed backward swaps. The correction after normalization is $B\lceil\log_2(n-1)\rceil/(2N)$. `Six.guard` and `Six.adjacent_max` exhibit a width-three instance. |
| Theorem 4 | [Enumeration](../MathProofs/MajorityChord/Enumeration.lean) · [Obstruction](../MathProofs/MajorityChord/Obstruction.lean) | `mem_generate`, `generate_nodup`, `extensions_eq`, `size_eq`, `votes_eq`, `defect_eq` and `loss_eq` certify counting by eligible prefixes. `Obstruction.global_max`, `.not_adjacent_max` and `.above_third` extract the conclusions from exact counts. |
| The two columns | [Nine](../MathProofs/MajorityChord/Nine.lean) · [Ten](../MathProofs/MajorityChord/Ten.lean) | In each namespace `strict`, `width`, `size`, `counts`, `majority`, `adjacent_counts`, `swap_counts`, `witness` and `failure` check the example. Each table entry is proved equal to a vote count, including the diagonal. In the main module `Nine.maxima` and `Ten.maxima` give the actual rational values and attainment. |
| Theorems 5 and 6 | [Module](../MathProofs/MajorityChord/Module.lean) | `adjacent_transfer` uses the two ends of a chain with an integer target $T$. `AutonomousThree.reorder`, `.swap_ab`, `.swap_bc`, `.thirds` and `.gap` derive the hypotheses needed for `.adjacent_third`. Rounding up to $T=\lceil Nt\rceil$ costs less than two votes in the doubled gap condition, so the integer inequality allows one extra vote. In the triple case $3T=N$ exactly. |

## Boundaries

Both obstructions have a consecutive pair strictly above one third. The library proves neither a general one-third theorem nor a counterexample to it. It gives the width-three ten-label witness without asserting minimality. The lower-bound census and the separate infinite ladder argument in the original research notes are outside these results.
