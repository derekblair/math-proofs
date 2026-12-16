# A five-mark register with all pair periods retained

[Paper](../../preprints/prescribed-cdc/paper.pdf) · [Lean reduction](../../lean/MathProofs/PrescribedCDC/Register.lean) · [Data](../../lean/MathProofs/PrescribedCDC/rows.txt) · [Receipt](../../VERIFY-186.md)

**[COMPUTED]** The programs here are separate C++20 implementations of discovery and verification. They share no source files or in-memory state. A successful replay is evidence for the remaining finite proposition. No program result enters Lean as a proof.

## Format

The first line represents the singleton leaf marked 4. Each subsequent line represents one orbit of a profile under the permutations of the five marks. Each line has four unsigned decimal words and one string of 32 digits, separated by single spaces.

* Point `(u,v)` occupies bit `16*u+v`, starting at the low bit of the first word. Nibble bit `i` is mark `i` for `0 ≤ i < 4`. The hidden mark completes the two parities to 0 and 1. Recover it before moving any mark.
* Mask bit `i` assigns mark `i` to side one. Digit `m` in left-to-right, zero-based order is the clipped upper bound for that mask with a side-zero virtual parent.
* With child points `(u,v)` and `(p,q)`, use XOR for all additions. Include `(r,t)=(v+p+q,u+q)` and `(r,t+r)`. Bound `m` by the minimum of 4, the sum of the input bounds at `m`, and one plus the corresponding sum at `31-m`.

## Reproduction

Run from the repository root with an existing C++20 compiler. The example writes new outputs to a temporary directory and compares against the committed register. The last command also works independently of the generator.

```sh
work=$(mktemp -d)
src=research/prescribed-cdc-register
rows=lean/MathProofs/PrescribedCDC/rows.txt
g++ -std=c++20 -O3 -march=native "$src/enumerate.cpp" -o "$work/enumerate"
g++ -std=c++20 -O3 -march=native "$src/replay.cpp" -o "$work/replay"
"$work/enumerate" > "$work/rows.txt"
cmp "$work/rows.txt" "$rows"
"$work/replay" < "$rows"
```

`enumerate.cpp` takes one relative orientation at a time, fixing a representative on the left. It limits the search to unordered pairs of thin orbits, retains the exact profile on each non-full join and propagates cap increases to a fixed point at each mass. It also closes the bounds under every permutation fixing a profile. No four-mark solver or period exclusion is used.

`replay.cpp` starts from the final bytes. It checks the seed, expands the 120 permutations of each representative, checks that richness and duplicate-image bounds agree, and verifies all five leaves. It then visits every representative against all distinct right images with total size at most 256, including both operand orders. For a non-full thin join, the corresponding image must exist and dominate all 32 bounds. A disjoint pair must fail a cut test or have the exceptional types and sizes. Duplicate images are identified by equality of all four words. Hashes only locate candidate matches.

The expected final counts are

```text
representatives 53305 images 5391401 leaves 5
thin 4039 pairs 287388630305 inspected 24277470756 steps 1349502915 covered 166016410 disjoint 996120245 gaps 27
```

`steps` counts thin pairs after the total-size shortcut. `covered` counts those whose join is non-full. The 27 exceptional pairs are ordered, with duplicate right images removed. The [original argument](../prescribed-cdc-robust-five/PROOF.md) uses a different pruning rule and a different register.

## Counting the remaining tests

Run `python3 research/prescribed-cdc-register/census.py < lean/MathProofs/PrescribedCDC/rows.txt`
from the repository root with Python 3.10 or later. This script counts how often the
hypotheses of the tests in [Screening](../../lean/MathProofs/PrescribedCDC/Screening.lean)
hold. It neither computes the surviving products nor proves a Lean equality.

Each line gives a number of pairs and the corresponding number of relative
orders before deduplicating images. The triangle includes the diagonal and
excludes the seed paired with itself. The leaf line uses five positions per
thin partner. All subsequent pair counts exclude the seed and use 120 orders.
For the line-width test, sort each list of sixteen widths in descending
order and match rank `j` with rank `15-j` on the other side (zero based).
A sum greater than sixteen gives more than sixteen heavy lines across the
two lists for complementary thresholds. Conversely, if the counts of heavy
lines sum to more than sixteen, some such matched pair is heavy on both sides.

```text
triangle 125354322 15042518640
leaf joins 4038 20190
terminal 1088753 130650360
thin 7677675 921321000
closure 5964100 715692000
both 61958 7434960
union 6990895 838907400
remaining orders 838927590
```

## A certificate for terminal contact

[contact.txt](../../lean/MathProofs/PrescribedCDC/contact.txt) is a postfix
Boolean formula. It contains 24,410 atom occurrences and 24,409 binary
connectives. It is sufficient for terminal contact between all non-seed
rows. [Seed](../../lean/MathProofs/PrescribedCDC/Seed.lean) treats the leaf.
The kernel checks the formula separately from the search that found it.

| Token | Left interpretation | Right interpretation |
|---|---|---|
| `0` through `255` | The point with this index is present | The same point is present after relabelling |
| `256 + 4*(m-1) + k` for masks 1 through 30 and `0 ≤ k ≤ 3` | The mask costs at most `k` | The mask costs at most `3-k` |
| `384` | Flagged small entry | Flagged large entry |
| `385` | Flagged large entry | Flagged small entry |
| `&` | Conjunction | Disjunction |
| `\|` | Disjunction | Conjunction |

The small and large flags apply to three and five specific entries respectively.
The checker verifies the cardinality of each flagged entry. Positions in a
column use blocks of 256. For a non-seed row of zero-based file index `r`,
the bit number is `r-1` through row 56 and `r-1+200` thereafter. This accounts
for the 200 padding positions in the first block.

For simultaneous truth on the two sides, descend to a child where both
interpretations hold. At a leaf we have a common point, an incompatible
cut, or the numerical size gap. The left formula checks all representatives
at once. Its dual checks all representatives under each of the 120
permutations. The [formal proof](../../lean/MathProofs/PrescribedCDC/ContactProof.lean)
derives the terminal implication from those checks.

To reproduce the search with an existing C++20 compiler, run from the root.

```sh
work=$(mktemp -d)
src=research/prescribed-cdc-register
family=lean/MathProofs/PrescribedCDC
g++ -std=c++20 -O3 -march=native "$src/separate.cpp" -o "$work/separate"
"$work/separate" < "$family/rows.txt" > "$work/contact.txt"
cmp "$family/contact.txt" "$work/contact.txt"
```

The search splits lists of candidate left and right entries. It chooses an
atom by sampling both lists, favouring many simultaneous hits. The two
recursive branches cover the pairs missed by the chosen atom. Its sampled
score affects the shape of the formula only. Lean evaluates the result
against the entire register, with no sampling or assumption about how
duplicates were handled by the generator.

## Product witnesses for the five leaf positions

For every mark and every thin non-seed partner, [leaf.txt](../../lean/MathProofs/PrescribedCDC/leaf.txt)
names an entry that represents the product. Each line starts with a mark and a
permutation code. The remaining numbers on that line have the form
`65536 * partner + witness`, using the column positions defined above.
There are 20,190 comparisons on 644 lines.

Starting from the identity permutation written as a list, read four base-five
digits of the code, least significant first. At digit number `i` from zero,
exchange positions `i` and `digit` in the list. The resulting permutation
acts on the witness. For every output point the checker compares the labelled
witness with the disjunction of two input probes, one per orientation. It
checks the bound at thresholds one through four on every mask. For each mark,
[LeafCoverage](../../lean/MathProofs/PrescribedCDC/LeafCoverage.lean) proves
that every live row missing from the partner list has a complete line.

Regenerate with Python 3.10 or later from the root.

```sh
work=$(mktemp -d)
src=research/prescribed-cdc-register
family=lean/MathProofs/PrescribedCDC
python3 "$src/witness.py" < "$family/rows.txt" > "$work/leaf.txt"
cmp "$family/leaf.txt" "$work/leaf.txt"
```

The search uses point sets only. The kernel checks point equality, position
validity, the 32 bound inequalities and coverage independently of the search.

## A certificate for the thin products

[tail.txt](../../lean/MathProofs/PrescribedCDC/tail.txt) supplies hints for
`Register.tailClosed`, the closure of all thin products between non-seed rows.
The kernel recomputes every product, so a wrong hint can only make a check fail.

* `thin q_0 … q_{N-1}` lists the column positions of the 4,038 thin non-seed
  rows, sorted by size and then by position. Position 0 is the second line of
  `rows.txt`, a two-point row. The seed has no position.
* For each left operand `t = 0, …, N-1` in order, `left hi` ends its window of
  right operands `t ≤ u < hi`. Either `hi = N` or the sizes of `t` and `hi`
  sum to more than 256. The chunks of `t` follow.
* `chunk b0 nb lo hi exact pm` tests the right operands `lo ≤ u < hi` in all
  120 relative orders, inside the blocks of 64 rows `b0 ≤ B < b0+nb`. The
  hexadecimal mask `pm` selects the left points used as translations. A cheap
  chunk (`exact = 0`) proves every product full from these translations alone.
  An exact chunk uses all 256 bits.
* Each run `run f w_1 … w_n` after an exact chunk moves the witnesses at the
  listed positions by relabelling `f < 120`. Its base-five code has digits
  `f mod 5`, `⌊f/5⌋ mod 4 + 1`, `⌊f/20⌋ mod 3 + 2` and `⌊f/60⌋ + 3`, least
  significant first, read as for the leaf witnesses. Every product of the
  chunk that is not full must equal one moved witness, with its joined bounds
  at most the moved bounds on all 32 masks.

The file has 5,230 chunks, of which 1,637 are exact, with 62,072 runs
naming 621,626 witnesses. `tailcert.cpp` searches for them and sizes each
chunk by a model of the memory that the kernel needs to check it.
`tailmods.py` groups consecutive chunks into 1,931 declarations
`batch a n = true`, each proved by `decide +kernel`, and spreads them over
43 modules in `TailChecks/`. Regenerate both from the root with an
existing C++20 compiler and Python 3.10 or later.

```sh
work=$(mktemp -d)
src=research/prescribed-cdc-register
family=lean/MathProofs/PrescribedCDC
g++ -std=c++20 -O3 -march=native -pthread "$src/tailcert.cpp" -o "$work/tailcert"
"$work/tailcert" "$family/rows.txt" 8 > "$work/tail.txt"
cmp "$family/tail.txt" "$work/tail.txt"
python3 "$src/tailmods.py" "$family/rows.txt" "$family/tail.txt" "$work"
diff -r "$family/TailChecks" "$work/TailChecks"
```

The thread count changes only the running time. The program stops with an
error if some product has no witness or a witness bound is too small. In
[TailSound](../../lean/MathProofs/PrescribedCDC/TailSound.lean) Lean derives
`tailClosed` from the passing chunks, the windows and the checked data.
