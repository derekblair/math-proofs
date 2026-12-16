# Counting linear extensions and minimizing jumps

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Fast counter](../../lean/MathProofs/PolyspacePoset/FastCounter.lean) · [Count and minimum](../../lean/MathProofs/PolyspacePoset/UniformDevice.lean) · [Verification](../../VERIFY-176.md) · [Research reports](../../research/reports/2026-11-29-polyspace-poset-algorithms/)

For a finite labelled poset the paper gives deterministic polynomial-space algorithms for the full jump histogram and minimum jump number in $O^*(2.4889^n)$ bit time, and for the number of extensions alone in $O^*(2.47144^n)$ bit time.

For strict comparison matrices, [Volume.bounded_numbered](../../lean/MathProofs/PolyspacePoset/BoundedChoice.lean) gives the same count from both evaluators. The jump result is attained and optimal. [Serial.serial_count](../../lean/MathProofs/PolyspacePoset/BitBound.lean) verifies a serial traversal on lists and proves that its allocation trace fits an arena of polynomial capacity. For arbitrary lists, `PolyspacePoset.count_and_jumps` verifies every histogram bin.

The faster evaluator has a [discrete volume proof](../../lean/MathProofs/PolyspacePoset/VolumeIdentity.lean). The proof counts permutations with a distinct auxiliary label for each endpoint occurrence, then cancels signed terms by exchanging the two labels of each residual pair. Lean proves exact integer scaling, all four prices, their joint selection, and equality with the count. The weighted traversal uses fixed-width residues for the signed sums and products. Lean proves exact decoding, including a zero remainder after restoring division.

[Store.bit_execution](../../lean/MathProofs/PolyspacePoset/BitExecution.lean) gives one program per dimension for the jump evaluator. It reads the strict comparison bits, builds the recursive tables, evaluates the two terminal passes and writes both answers. [Store.tape_execution](../../lean/MathProofs/PolyspacePoset/FlatExecution.lean) proves that a flat instruction list reaches its halt address in at most $\mathrm{bitFactor}(n)\,2.4889^n$ transitions with $\mathrm{dataSpace}(n)$ bits of data memory. Both functions are polynomial.

[Store.serial_control](../../lean/MathProofs/PolyspacePoset/SerialControl.lean) avoids expanding the full instruction list. It keeps pending work on a bit string, generates one local block at a time and reads instructions one bit at a time. Lean proves that both stores together occupy polynomially many bits at instruction boundaries. The $O^*(2.4889^n)$ bound covers online transitions, control probes, serializer visits, emitted bits and even a full rewrite of both stores at each step.

[Physical.interpreter](../../lean/MathProofs/PolyspacePoset/PhysicalResult.lean) starts with just the matrix bits on its data tape. A moving head reads and writes individual bits. A stack of markers tracks nesting while skipping an unchosen branch. A separate writer converts each local syntax tree into the machine’s instructions. Lean bounds the combined interpreter and writer by $O^*(2.4889^n)$ moves and polynomial space, including their temporary stacks at every move.

[Builder.count_and_minimum](../../lean/MathProofs/PolyspacePoset/UniformDevice.lean) includes generation in the $O^*(2.4889^n)$ move and polynomial space bounds. One fixed finite device covers initialization, all core calls, both terminal orientations, both scans and all three filters, including every exhausted case. It emits the required tree, restores the dimension and clears its input and work stacks. The linked machine returns the count and attained minimum. Its space bound holds at every move.

**Faster count.** The [selector](../../lean/MathProofs/PolyspacePoset/SelectorDevice.lean) reads the comparison matrix, constructs three matchings and compares the four prices by integer cross multiplication. The [controller](../../lean/MathProofs/PolyspacePoset/BranchBound.lean) meets the $O^*(2.47144^n)$ move bound through completion of A or entry to the weighted branch. The latter receives the selected decomposition and the comparison flags.

For U, B and C, [signed expansion](../../lean/MathProofs/PolyspacePoset/SignedDevice.lean) generates the two or six child requests. The [visit bound](../../lean/MathProofs/PolyspacePoset/SignedBudget.lean) includes the interval charges, with at most $5n+1$ pending signed requests. [Singleton evaluation](../../lean/MathProofs/PolyspacePoset/LeafDevice.lean) checks endpoint occurrences and gates, computes the prefix degree and returns the transition word. [Multiply-add](../../lean/MathProofs/PolyspacePoset/ResidueJoin.lean) and [signed accumulation](../../lean/MathProofs/PolyspacePoset/SignedDeposit.lean) operate on fixed-width binary words. [Recovery](../../lean/MathProofs/PolyspacePoset/RecoveryEnd.lean) starts with the full residue and separate size registers. It computes the required width, copies the low bits and performs scaling and exact division in the same bank.

[Weighted.fast_counter](../../lean/MathProofs/PolyspacePoset/FastCounter.lean) gives one fixed controller for the entire count in $O^*(2.47144^n)$ moves and polynomial space. [Midpoint execution](../../lean/MathProofs/PolyspacePoset/MidpointRun.lean) scans subsets in core order, checks the ideal condition, runs the left and right calls sequentially and combines their words. [Signed traversal](../../lean/MathProofs/PolyspacePoset/SignedTrace.lean) returns the full residue. Each [rewrite](../../lean/MathProofs/PolyspacePoset/RewriteDevice.lean) includes copying the continuation. The [controller](../../lean/MathProofs/PolyspacePoset/CounterMachine.lean) transfers the result and the two unary sizes to the recovery bank one bit at a time. [Verification](../../VERIFY-176.md#weighted-execution) covers every step through halt.

## Reproduction

The source uses LaTeX with Latin Modern. The PDF was typeset with Tectonic 0.17.0 and the cached default v33 bundle. From this directory, with the same bundle available locally, use

~~~sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
~~~

[Independent checks](checks.py) use Python 3 and the standard library. They compare finite examples using exact fractions, direct permutations and small core decompositions. The exhaustive routines are test oracles. They give no asymptotic guarantee.
