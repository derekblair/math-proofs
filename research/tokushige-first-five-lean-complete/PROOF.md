# Tokushige Problem 12: the first five inequalities for every admissible length
 
For any ordered word of length n = 3k+1 of columns carrying five ternary center
digits, one can mark each column with a single ternary digit. In each row,
form the three histograms of marked digit minus center digit, modulo 3.
For row i (one-based), every one of these hue counts is between k+1-i and
k+i, inclusively. In row 1, the color-0 count can be fixed to k+1 and the
other two counts to k. The marking is on the original, ordered columns.
 
The bounds are the integer form of the first five strict inequalities in
[Tokushige's problem, §3.2](https://arxiv.org/pdf/2406.19945v3#page=7):
simultaneous Hamming distances to all three constant shifts deviate from
2n/3 by strictly less than i. DistanceBridge.lean checks the equivalence
in the proof's representation and gives a direct denominator-cleared
statement. This is not a full solution covering the later inequalities,
a new burning number, or a priority claim. Earlier complete results in
short dimensions include the [n=4,7 formalization](https://ideosphere.ai/papers/hamming-burn)
and a distinct [n=19 exact computation](https://hexagonmath.org/pdf/2611.01429v1).
 
## Source and exact replay
 
Use [official Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1)
(Lean compiler commit 5045d0056413266e57c625dcd7c365b10e377c52) and Python 3
on Linux. The proof uses Std and ordinary, kernel-checked decide, not native
decide or a trusted external solver. The archive contains named source files,
the fixed tape and rosters, and a deterministic emitter. No prior OLean
files from this project are required.
 
    sha256sum -c SHA256SUMS
    tar -xzf first-five-lean-source.tar.gz
    python3 REPLAY.py src build
    cp DistanceBridge.lean build/
    (cd build && LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}" lean -j 1 DistanceBridge.lean)
 
Serial checking keeps individual modules small: paired numeric and geometric
proofs for 74 certificate shards discharge all reduction premises. The
residual arithmetic for lengths 1, 4, 7, 10, 13 and 16 and the reinsertion
invariant are checked separately. The final module applies both discharged
theorems to every length, restoring the original column order. The archived
standalone assembly can also be emitted by
python3 src/tokushige-five-assemble-lean.py src; this is a source check, not
the verified resource-bounded build recipe.
 
The definitive theorem is TokushigeFiveBlocks.first_five_calibrated.
The direct bounded-distance theorem is
TokushigeFiveBlocks.tokushige_first_five_distances. The audit permits only
propext, Classical.choice and Quot.sound in either ancestry. Lean.log and
Distance.log contain the precise check output. This replay is for the exact
standalone toolchain above; it does not assert a repository-wide CI pass or
a check on the repository's separate Lean toolchain.
