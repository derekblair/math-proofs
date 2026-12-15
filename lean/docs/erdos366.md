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
| [Directional](../MathProofs/Erdos366/Directional.lean) | `sweep27_iff` proves `sweep27 = true ↔ Exclusion (10 ^ 27)`. The reverse implication transfers the regional proof to the original Boolean. |
| [Closed](../MathProofs/Erdos366/Closed.lean), [Main](../MathProofs/Erdos366/Main.lean) | The 44 adjoining intervals cover every $1\le a\le100000$. `clear15` joins their proofs. `exclusion15` adds the last successor. |
| [Streams](../MathProofs/Erdos366/Streams.lean), [Boxes](../MathProofs/Erdos366/Boxes.lean) | `stream_spec` checks a consecutive run in $a$. `Boxes.checked` verifies all three upper faces and each admitted pair $b,c$. The cut lemmas join contiguous intervals. |
| [Limit](../MathProofs/Erdos366/Limit.lean), [Runs](../MathProofs/Erdos366/Runs.lean), [Cover](../MathProofs/Erdos366/Cover.lean) | The coordinate table uses primes through 2,500. The complete height bound uses the certified prime product through 251,189. The 281 regions include one cube row and 290,498 independent box checks. |
| [Cubes](../MathProofs/Erdos366/Cubes.lean) | `cubes27` handles $m=x^3$ by testing a quadratic on the possible linear factors. |
| [Squares](../MathProofs/Erdos366/Squares.lean) | `squares27` deduces that the square root of a 3-full square is 2-full. It tests both neighbors of this root. For fourth powers the linear factor gives a shorter list. |
| [PrimeTable](../MathProofs/Erdos366/PrimeTable.lean), [HighPowers](../MathProofs/Erdos366/HighPowers.lean) | `primeTable_eq` certifies the full prime product in 16 parts. `highPowers27` treats all exponents from 5 to 89 and rules out higher exponents by height. |
| [Extended](../MathProofs/Erdos366/Extended.lean) | `exclusion27` combines the cover with `endpoint27`. The resulting `directional27`, `both_three_27`, `sweep27_verified` and `remaining_verified` have no computational hypotheses. |

## How to follow the proof

Theorem `Boxes.cover` establishes `Cell 1 1 1 0 0 0`. Each zero upper bound means that the corresponding coordinate runs to infinity subject to $1<m\le10^{27}$. Theorem `Boxes.global` obtains the unique form $m=a^3b^4c^5$ for $m=n+1$ and uses the cover unless $n=10^{27}$. In that case 7 divides $m$ and $7^3$ does not. The reverse implication of `sweep27_iff` proves the value of the original Boolean. The previous residual question, concerning successors outside the perfect powers above $10^{23}$, follows as `remaining_verified`.

The [generator](../../preprints/erdos366/checks/partition.py) produces the boundaries. `box%` abbreviates one application of `verify`. `cubeRuns%` combines neighboring intervals of length 16,384. Both expand to proof terms with closed kernel reductions. Twelve chains of imports allow regions to compile concurrently. The checked-in files suffice to build the proof, and the verification report provides the build order and audit.

## Fixed coefficients and special powers

- [Local](../MathProofs/Erdos366/Local.lean) proves `local_iff_everywhere` for $A=b^4c^5$ and $B=d^3$. Its good-prime argument sums powers over the nonzero field elements. The lifting proof and Chinese remainder step are included.
- [LocalCount](../MathProofs/Erdos366/LocalCount.lean) gives `Census.mem_pairs`, injectivity and a weighted count. Each admissible pair contributes one, plus $10^8$ if locally soluble. The entire grid has fewer than $10^8$ entries. [LocalRows](../MathProofs/Erdos366/LocalRows.lean) splits the calculation into nine blocks. `Census.local_census` counts 211,189 pairs, 181,052 obstructed and 30,137 locally soluble.
- [Powers](../MathProofs/Erdos366/Powers.lean) gives the exact tests `full_cube_iff` and `full_fourth_iff`. The two external sweeps to $x=10^{14}$ use these reductions.
- [Pell](../MathProofs/Erdos366/Pell.lean) proves the descent, squarefree support restriction, reconstruction, and an upper bound for the first index. `pell_test_iff` explicitly assumes the two specializations of Cohn and Bennett–Walsh. [PellCount](../MathProofs/Erdos366/PellCount.lean) proves `squarefree_count`, `relevant_count`, `warmed_count` and `multiplier_obstruction` in `PellCheck` unconditionally. `PellCheck.no_pell_solution` still takes the two classical hypotheses.
- [Residues](../MathProofs/Erdos366/Residues.lean) proves `ramified_cube_neighbors` for both orders of the bases and both orientations, given the displayed factorization and coprime exponents. The proof includes all reductions and finite tables. The classical arguments producing coprime exponents in the sparse-prime dossier are outside this theorem.
