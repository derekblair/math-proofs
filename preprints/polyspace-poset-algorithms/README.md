# Counting linear extensions and minimizing jumps

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](../../lean/MathProofs/PolyspacePoset/BoundedChoice.lean) · [Verification](../../VERIFY-176.md) · [Research reports](../../research/reports/2026-11-29-polyspace-poset-algorithms/)

For a finite labelled poset the paper gives deterministic polynomial-space algorithms for the full jump histogram and minimum jump number in $O^*(2.4889^n)$ bit time, and for the number of extensions alone in $O^*(2.47144^n)$ bit time.

For strict comparison matrices, [Volume.bounded_numbered](../../lean/MathProofs/PolyspacePoset/BoundedChoice.lean) gives the same count from both evaluators. The jump result is attained and optimal. [Serial.serial_count](../../lean/MathProofs/PolyspacePoset/BitBound.lean) verifies a serial traversal on lists and proves that its allocation trace fits an arena of polynomial capacity. For arbitrary lists, `PolyspacePoset.count_and_jumps` verifies every histogram bin.

The faster evaluator has a [discrete volume proof](../../lean/MathProofs/PolyspacePoset/VolumeIdentity.lean). The proof counts permutations with a distinct auxiliary label for each endpoint occurrence, then cancels signed terms by exchanging the two labels of each residual pair. Lean proves exact integer scaling, all four prices, their joint selection, and equality with the count. The weighted traversal uses fixed-width residues for the signed sums and products. Lean proves exact decoding, including a zero remainder after restoring division.

[Store.bit_execution](../../lean/MathProofs/PolyspacePoset/BitExecution.lean) gives one program per dimension for the jump evaluator. It reads the strict comparison bits, builds the recursive tables, evaluates the two terminal passes and writes both answers. [Store.tape_execution](../../lean/MathProofs/PolyspacePoset/FlatExecution.lean) proves that a flat instruction list reaches its halt address in at most $\mathrm{bitFactor}(n)\,2.4889^n$ transitions with $\mathrm{dataSpace}(n)$ bits of data memory. Both functions are polynomial.

[Store.serial_control](../../lean/MathProofs/PolyspacePoset/SerialControl.lean) avoids expanding the full instruction list. It keeps pending work on a bit string, generates one local block at a time and reads instructions one bit at a time. Lean proves that both stores together occupy polynomially many bits at instruction boundaries. The $O^*(2.4889^n)$ bound covers online transitions, control probes, serializer visits, emitted bits and even a full rewrite of both stores at each step.

[Physical.interpreter](../../lean/MathProofs/PolyspacePoset/PhysicalResult.lean) starts with just the matrix bits on its data tape. A moving head reads and writes individual bits. A stack of markers tracks nesting while skipping an unchosen branch. A separate writer converts each local syntax tree into the machine’s instructions. Lean bounds the combined interpreter and writer by $O^*(2.4889^n)$ moves and polynomial space, including their temporary stacks at every move.

[Builder.handled_device](../../lean/MathProofs/PolyspacePoset/SourceCases.lean) gives a single finite device and a polynomial transition bound for the initial bin and readout tree, every terminal request, scans with work left and positive-depth core calls on singletons. Each run consumes the bits, emits the exact required tree, restores the dimension and clears all work stacks.

**Scope of the resource theorems.** The interpreter charges one move per generator call. [Builder.generates_of_needed](../../lean/MathProofs/PolyspacePoset/SourceCases.lean) reduces [the full generator obligation](../../lean/MathProofs/PolyspacePoset/SourceDevice.lean) to the other core cases, exhausted scans and filters. [Physical.uniform_of_generator](../../lean/MathProofs/PolyspacePoset/PhysicalResult.lean) would then include generation in the bit bound. [Division.recover_loaded](../../lean/MathProofs/PolyspacePoset/DivideRecovery.lean) proves the final division on six stacks from the scaled operands. The faster counter still needs to construct and load them on the same bounded store as its traversal. The [verification report](../../VERIFY-176.md#remaining-obligations) specifies both gaps.

## Reproduction

The source uses LaTeX with Latin Modern. The PDF was typeset with Tectonic 0.17.0 and the cached default v33 bundle. From this directory, with the same bundle available locally, use

~~~sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
~~~

[Independent checks](checks.py) use Python 3 and the standard library. They compare finite examples using exact fractions, direct permutations and small core decompositions. The exhaustive routines are test oracles. They give no asymptotic guarantee.
