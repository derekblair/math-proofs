# Verification of PR #168

**PASS for the input-access theorem.** The explicit and packed lower bounds for randomized four-cycle detection are unconditional in Lean at the repository pin. The [paper](preprints/c4-input/paper.pdf), [Lean map](lean/docs/c4-input.md) and [theorem](lean/MathProofs/C4Input/Main.lean) specify the model.

## What the proof establishes

For each prime $q$, let $v=q^2+q+1$, $n=2v$ and $m=(q+1)v$. On a single fixed negative instance the expected number of probes, even capped at $m$, is at least

* $m/6$ when one read returns one neighbor ID, independent of register width,
* $m/(6(\lceil w/\ell\rceil+1))\ge m\ell/(18w)$ for an arbitrary $w$-bit window of contiguous $\ell=\lceil\log_2 n\rceil$ bit IDs and $w\ge\ell$.

`C4Input.headline` produces instances above every size threshold. It uses the concrete projective plane over a prime field and proves $n^3\le8m^2$ and $m^2\le n^3$. Hence the lower bounds have the claimed orders along infinitely many sizes. `scanUpper` also supplies a deterministic, zero-error $m$-probe strategy on the explicit family.

The strategy can compute freely on its random seed and all replies. The hypotheses of `Detects` are a probability law, integrability of bounded observables and two-sided error at most $1/3$ on every simple input. The proof only uses the negative input and its switches. `mixtureSeparates` and `probeBound` also handle average error at most $1/3$ under the balanced mixture. Variable stopping times and arbitrarily large seed spaces of type `Type` are allowed.

## Independent checks

I started from the clean detached worktree at `5f1b7765e3e8917c895ed3db2c2c487c35fb5b79`, checked out `peter/c4-input-model-threshold-20261129`, and incorporated master `17fa64c155a015b3d83be2738fa33bdbc5b71d82` without conflicts. Both original checksum manifests matched. The dossier is unchanged. I treated its programs as text only, disabled Git hooks and ran no dossier code.

I constructed the finite examples separately by completing the affine lines $y=sx+t$ and the verticals with direction points and adding the line at infinity. I checked both degrees, uniqueness of joining lines, the legal partner count at every flag, all four distinct physical addresses, each address's frequency, and the surviving old paths at each switch.

| $q$ | $n$ | $m$ | Ordered switches | Changes per slot | Surviving paths for the first new edge |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 14 | 21 | 168 | 16 | 1 |
| 3 | 26 | 52 | 1,404 | 54 | 2 |
| 5 | 62 | 186 | 23,250 | 250 | 4 |
| 7 | 114 | 456 | 156,408 | 686 | 6 |

The 181,230 cases agree with the formulas. The general proof only needs one surviving path. It discards the second point and the intersection of the old and new lines. Every fixed slot changes in $2q^3$ of $mq^3$ switches. Charging differences to the rejecting **baseline** path avoids any independence assumption on later queries. A probe touching at most $k$ fields distinguishes at most $2kq^3$ switches. Integrating the resulting pointwise inequality gives $m\le6k\,\mathbb E\min(T,m)$.

## Limits and secondary claims

I checked the [full Pant–Williams argument, §6](https://arxiv.org/html/2606.27727v1#S6). Lemma 26 treats high degrees, the proof of Theorem 6 charges adjacency preprocessing, and Lemma 29 supplies the packed sorting term. Keeping the preprocessing cost gives the comparison $O(n^{3/2}+n^2\log^2 n/w)$. Rows missing a neighbor must be masked or tagged uniquely before duplicate detection. The comparison for $w\ge\sqrt n\log^2 n$ relies on that external algorithm. The Lean result counts probes and gives no unrestricted word-RAM speedup. The proposed packed runtime remains open. Sorted input or input-specific side indexes are outside the proof.

The [supplement](research/c4-input-model-threshold/packed-operation-models/PROOF.md) makes two separate per-list claims. In its routing model, $O(1)$ addressed words expose $O(B)$ identities. Even allowing copying, the address and destination-subset choices give at most $2^{O(B+\log N)}$ successor occupancies. For $B$ dividing $N$, the required number of ordered block partitions is $N!/(B!)^{N/B}$. In the equality-only model a step can expose at most $\binom{cB}{2}$ lineage pairs before the first differing reply. These counts support the stated restricted barriers. I independently recovered the control totals of 82,104 rank assignments, 2,706 placements, 29,543 one-step states and 598 duplicate cases. The supplement is informal. Neither argument implies a bound against shared work across columns or general bit operations.

## Build and trust checks

The eight-module family is imported by `lean/Mathproofs.lean`. The isolated check uses the pinned Lean 4.35.0 toolchain and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The family has no dependency on other project modules.

On 2026-12-14 I exported commit `e82a95c0e2c3a4b820eb6bdc5becd9e939bf4611` into a fresh directory. The tested `lean/MathProofs/C4Input` Git tree is `dbfff9d3a750753b85531a5db9a2f1c8ef859f9c`. The subsequent manuscript and verification changes leave all Lean files byte-identical.

* All nine package revisions matched `lean/lake-manifest.json`. With only pinned dependency outputs on the initial search path, I compiled each source in dependency order with `lean -DwarningAsError=true` into a new empty output tree. All eight modules passed.
* The scoped scan found zero occurrences of `sorry`, `admit` or `native_decide`. Transitive `Lean.collectAxioms` checks across 183 declarations, including 106 theorem entries, found only `propext`, `Classical.choice` and `Quot.sound`. The same three occur in `#print axioms C4Input.headline`.
* A missing-module negative control was rejected. `taskset -c 0 leanchecker --fresh -v MathProofs.C4Input.Main` replayed the full imported environment in a fresh kernel and exited 0. The build held the shared lock. Free root space stayed above 100 GiB at every check.
* The local build covers the family. Repository-wide [Lean Action CI](https://github.com/derekblair/math-proofs/pull/168/checks) is tracked separately by GitHub.

## Paper

Two consecutive runs of `pdftex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex` in an isolated directory containing the paper source produced identical output. I inspected the four rendered pages and verified the checked-in files against those builds.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/c4-input/paper.tex) | `f256c8047e59957810757adcb3d9275f3b61cf8f136be15220a0545988bb494f` |
| [paper.pdf](preprints/c4-input/paper.pdf), 4 pages | `b75c9b6c9859cc23279c99f48e3f9d760f44569e275be0dbcf08df8823808d07` |
