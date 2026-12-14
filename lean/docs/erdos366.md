# Erdős 366 in Lean

Start at [MathProofs.Erdos366.Main](../MathProofs/Erdos366/Main.lean). All names below are in the `Erdos366` namespace. The [paper](../../preprints/erdos366/paper.pdf) and [verification report](../../VERIFY-167.md) distinguish kernel computations from independent external replays.

## Directional question

`Full k n` says that every prime dividing $n$ divides it to at least the $k$th power. The quantifier over $n$ in `Exclusion N` enforces positivity and includes $N$. The theorem `reverse_controls` checks the opposite orientation at 8 and 12,167.

| Module | Main result |
| --- | --- |
| [Full](../MathProofs/Erdos366/Full.lean), [Normal](../MathProofs/Erdos366/Normal.lean) | `full_two_iff`, `full_three_iff` and the two uniqueness theorems give the canonical coordinates. The cube coordinate may share primes with the fourth and fifth coordinates. |
| [Residual](../MathProofs/Erdos366/Residual.lean) | `gcd_from_ancestor` permits remainder trees with noncoprime leaves. `classifier_10pow27` proves the wheel, gcd, division and final residual criterion for one input. |
| [Primes](../MathProofs/Erdos366/Primes.lean), [Balanced](../MathProofs/Erdos366/Balanced.lean) | `primorial_eq` and `sieve_eq` justify the prime tables. For positive $x\le D^2$, `clean_iff` detects any repeated prime using just the primes up to $D$. |
| [Fast](../MathProofs/Erdos366/Fast.lean), [Roots](../MathProofs/Erdos366/Roots.lean) | For $n\le10^{27}<2^{90}$ put $g=\gcd(n,P)$. `accepts_iff` uses $n/\gcd(n,g^{90})$ after the square test. `isPower_iff` checks residue masks and exact bisection for both powers. |
| [Scan](../MathProofs/Erdos366/Scan.lean) | `scan_iff` handles pruning by monotonicity. `band_iff` proves the check for $a\in[\mathrm{lo},\mathrm{hi})$. `clear_iff_exclusion` transfers the exhaustive search to the original predicate. |
| [Directional](../MathProofs/Erdos366/Directional.lean) | `sweep27_iff` proves `sweep27 = true ↔ Exclusion (10 ^ 27)`. The full evaluation is open. `directional_of_sweep` and `both_three_26_of_sweep` display the required input. |
| [Closed](../MathProofs/Erdos366/Closed.lean), [Main](../MathProofs/Erdos366/Main.lean) | The 44 adjoining intervals cover every $1\le a\le100000$. `clear15` joins their proofs. `exclusion15` adds the last successor. |
| [Streams](../MathProofs/Erdos366/Streams.lean), [Boxes](../MathProofs/Erdos366/Boxes.lean) | `stream_spec` checks a consecutive run in $a$. `Boxes.checked` verifies all three upper faces and each admitted pair $b,c$. The cut lemmas join contiguous intervals. |
| [Limit](../MathProofs/Erdos366/Limit.lean), [Cover](../MathProofs/Erdos366/Cover.lean) | `Boxes.large_eq` checks the product of primes through 39,811. The 33 region files prove coverage through $10^{23}$ with one cube row and 16,530 independent box checks. |
| [Cubes](../MathProofs/Erdos366/Cubes.lean) | `cubes27` handles $m=x^3$ by testing a quadratic on the possible linear factors. |
| [Squares](../MathProofs/Erdos366/Squares.lean) | `squares27` deduces that the square root of a 3-full square is 2-full. It tests both neighbors of this root. For fourth powers the linear factor gives a shorter list. |
| [PrimeTable](../MathProofs/Erdos366/PrimeTable.lean), [HighPowers](../MathProofs/Erdos366/HighPowers.lean) | `primeTable_eq` certifies the full prime product in 16 parts. `highPowers27` treats all exponents from 5 to 89 and rules out higher exponents by height. |
| [Extended](../MathProofs/Erdos366/Extended.lean) | `exclusion23` handles the last successor using 11. `perfectPowers27` combines the power cases. `sweep27_iff_remaining` makes the outstanding range exact. |

## The remaining range

The closed Boolean `sweep27` has no input files. Its specification ranges over $m=a^3 b^4 c^5$ through $10^{27}$ with $m>1$. The theorem `endpoint27` handles $m=10^{27}+1$. The full question is now equivalent to `Remaining`, which restricts to $10^{23}<n<10^{27}$ and excludes every representation $n+1=x^k$ with $k\ge2$. The candidate count of 3,448,898,007 in that range is external.

The [partition generator](../../preprints/erdos366/checks/partition.py) writes only Lean declarations. A row can be skipped only when the kernel validates the pruning condition. Every other test reduces in the kernel, including the checks of unbounded faces. Interleaved imports allow two chains of regions to build concurrently. Reproducing the proof from the checked-in sources requires no generator run.

## Fixed coefficients and special powers

- [Local](../MathProofs/Erdos366/Local.lean) proves `local_iff_everywhere` for $A=b^4c^5$ and $B=d^3$. Its good-prime argument sums powers over the nonzero field elements. The lifting proof and Chinese remainder step are included.
- [LocalCount](../MathProofs/Erdos366/LocalCount.lean) gives `Census.mem_pairs`, injectivity and a weighted count. Each admissible pair contributes one, plus $10^8$ if locally soluble. The entire grid has fewer than $10^8$ entries. [LocalRows](../MathProofs/Erdos366/LocalRows.lean) splits the calculation into nine blocks. `Census.local_census` counts 211,189 pairs, 181,052 obstructed and 30,137 locally soluble.
- [Powers](../MathProofs/Erdos366/Powers.lean) gives the exact tests `full_cube_iff` and `full_fourth_iff`. The two external sweeps to $x=10^{14}$ use these reductions.
- [Pell](../MathProofs/Erdos366/Pell.lean) proves the descent, squarefree support restriction, reconstruction, and an upper bound for the first index. `pell_test_iff` explicitly assumes the two specializations of Cohn and Bennett–Walsh. [PellCount](../MathProofs/Erdos366/PellCount.lean) proves `squarefree_count`, `relevant_count`, `warmed_count` and `multiplier_obstruction` in `PellCheck` unconditionally. `PellCheck.no_pell_solution` still takes the two classical hypotheses.
- [Residues](../MathProofs/Erdos366/Residues.lean) proves `ramified_cube_neighbors` for both orders of the bases and both orientations, given the displayed factorization and coprime exponents. The proof includes all reductions and finite tables. The classical arguments producing coprime exponents in the sparse-prime dossier are outside this theorem.
