# PR #156 verification · Exact rooted traces after sparse graph edits

**Verification in progress.** The paper was rebuilt twice with identical bytes. The fresh Lean build and replay are in progress.

[Draft PR](https://github.com/derekblair/math-proofs/pull/156) · [Paper](preprints/sparse-edit-rooted-traces/paper.pdf) · [TeX](preprints/sparse-edit-rooted-traces/paper.tex) · [Lean family](lean/MathProofs/SparseEditRootedTraces.lean) · [Proof map](lean/docs/sparse-edit-rooted-traces.md)

## Claim checked

Given only a bounded-degree observed graph on $n$ labels, the algorithm returns all $nH$ rooted cyclically nonbacktracking word counts for lengths 1 through $H$. The latent base is vertex-transitive. The number and type of edits are constrained as in the table. Fix the degree and edit bounds, short threshold where used, and a multiplier $L$ with $H\le L(1+\lfloor\log_2 n\rfloor)$. The resulting indexed schedule has bit charge at most $C n(1+\lfloor\log_2 n\rfloor)^6$ with an explicit graph-independent $C$. This is uniformly $o(n^2)$.

| Source claim | Lean theorem in `SparseEdit` | Verification |
| --- | --- | --- |
| [Single edit and star](research/near-double-girth-cycle-counting/recovered-base-rooted-trace/PROOF.md), [ambiguous pure edits](research/near-double-girth-cycle-counting/ambiguous-base-rooted-trace/PROOF.md) | `pure_trace`, `pure_fast` | Try all one-sided completions, including the small-$n$ case. A whole erased star is a bounded pure deletion. Both sign and count may be unknown. |
| [Mixed edits with an independent witness for each insertion](research/near-double-girth-cycle-counting/mixed-fingerprint-rooted-trace/PROOF.md) | `independent_trace`, `independent_fast`, `bounded_independent` | Branch recursively on an observed short detour. A true branch preserves the other witnesses. At most $s^i$ leaves for $i$ insertions. |
| [Mixed edits with dependent witnesses](research/near-double-girth-cycle-counting/dependent-short-witness/PROOF.md) | `dependent_trace`, `dependent_fast`, `bounded_dependent` | With base girth above $s$, every insertion must occur in a short observed cycle. Find the short edges $U$ and branch once on an anchor, then enumerate at most $s\binom{|U|-1}{i-1}$ sets for $i>0$. Zero insertions are handled in the pooled theorem. |
| [Majority fingerprint](research/near-double-girth-cycle-counting/modal-short-fingerprint/PROOF.md) | `modal_trace`, `modal_fast`, `bounded_modal` | The unchanged short vector must have a strict majority, with both insertion ends changed. The algorithm derives that vector by cancellation. `visible_size` uses only observed distances. |

The theorem uses the promises as input hypotheses. A supplied graph chart, edit list, true completion, automorphism, mode vector, admissible shortlist or external algorithmic lemma is unnecessary. The arbitrary reference label $r$ is available from any nonempty input. The three `bounded_` results pool unknown mixed-count guesses before the tournament.

### First-hand checks of the argument

* **Output.** `vertexWords_iff` and `word_count` establish a finite-set specification via legal triples, including the join across the end. `Result.output` connects this to every entry returned by `run`. The output retains orientation and does not require a girth promise at the requested lengths.
* **Cycles.** `cycle_iff`, `high_iff` and `independent_iff` identify the ball tests with closures of simple paths. Erasing the tested edge is essential. `anchor_spec` uses a walk, which can revisit vertices, but needs only a small set hitting an insertion. The two witness assumptions are different.
* **Algebra.** Instead of inverting a series as in the source packet, the new proof expands $C^h-B^h=\sum_{u<h} C^u(C-B)B^{h-1-u}$. Both sparse matrices are known at a trial. This removes the small inverse. Reversibility gives the necessary rows as columns. `correction_eq` holds for every trial, including false candidates, and `predict_exact` uses transitivity only for the correct trial.
* **Selection.** A disagreement tournament needs at most $M-1$ observed-graph probes for $M$ candidates. The selection rule may keep a wrong answer when both contestants are wrong. It always keeps the correct one when either is correct. No base-recognition step is assumed.
* **Cost.** `cached_eq` proves sparse table evaluation, `slot_cells` and `predecessor_cell` verify the table domains, `work_bound` counts the tables, correction slots, scans and probes, `cached_fits` bounds signed values for all candidates, and `scan_bound`, `tree_bound` and `modal_bound` count discovery visits. `bill_bound` combines those bounds with setup and a fourth-power charge per indexed record. `uniform_gain` quantifies one threshold over all finite label types. False candidates are allowed degree up to the input cap plus the trial budget. The counted model and its implementation by sparse dictionaries, subset generation and schoolbook arithmetic are explained in Section 6. The charge is for shared table evaluation. The formalization does not measure the VM evaluating extensional finite sets or certify a particular sorting library.

### Independent finite controls

I wrote separate scratch checks from the definitions, with no code imported from the research dossier. Direct enumeration of vertex strings supplied the reference values.

| Check | Outcome |
| --- | --- |
| All 4,096 ordered observed/candidate pairs on four labels, lengths 1–7 | All 114,688 signed diagonal corrections agreed, including nontransitive candidates. |
| Every graph on five labels, every present edge, thresholds 3–5 | All 15,360 two-ball tests agreed with direct simple-cycle enumeration. |
| The nine-cycle with edges 23 and 80 deleted | The false triangle plus six-cycle completion predicts two at length three on all six wrong vertices, while the observed graph is a forest. |
| Eight-cycle with chords 02 and 03 | The triangle witness for 03 disappears if 02 is removed first. |
| A two-switch on $C_9$ Cartesian $C_5$ | 33 unchanged short vectors, 12 changed, 14 candidate insertion edges. No new cycle of length at most four. All 360 output entries through length eight agreed. |

These checks exercise small cases and provide no timing evidence. All dossier scripts were treated as data. None were run or compiled.

## Scope of the verdict

The result concerns the positive adjacency-only headline. It does not extend to arbitrary mixed edits. The larger research collection includes different simple-cycle problems, lower-bound discussions and experiments. Those are outside this verification.

I checked the written comparison in Section 7 separately. For a bipartite Ramanujan base, both trivial eigenvalues contribute to the parity block. The squared-error estimate and the bound on walks lost per deleted edge give distinct positive half-power entries for a quadratic set of pairs. The product example keeps those walks within a horizontal layer. This uses [Lubotzky, Phillips and Sarnak](https://doi.org/10.1007/BF02126799) and the [nonbacktracking polynomial recurrence](https://arxiv.org/abs/math/0610550). The spectral examples, the [separate voltage construction](research/near-double-girth-cycle-counting/voltage-rigidity-barrier/PROOF.md) and the growing-parameter asymptotic examples are outside the fixed-parameter Lean headline. Explicit materialization is a particular comparator. No lower bound against implicit methods follows.

## Provenance

Starting PR commit `e9abb36cfc30d7ed1859260378a638ac710d330a` was combined with master `4d8225c75e3daecab390c67541c1842af5ed523a` in `c29c5cb25800caa2f797cb75bd94ec275b996fb4` before the new verification work. The dossier retains tree `95c99755a4c9946fde8405156f5a94263f20c333`. All nine dependency revisions matched `lean/lake-manifest.json`. There are no changes to the pin, package configuration or dependency manifest.

The 23 family files plus their umbrella are imported by `lean/Mathproofs.lean`. The proof directory has tree `1a08fe292e79a1a527f6152cabb3ce742d8be8d8` and the umbrella has blob `4275cd3715dba888900a0406b504f51874d69e47` at `431ac24cafdd819b640aa9a0dc7bd0836a7dbe45`.

## Manuscript

The [paper](preprints/sparse-edit-rooted-traces/paper.pdf) has **7 pages** and 201,164 bytes. The [reproduction instructions](preprints/sparse-edit-rooted-traces/README.md) use plain pdfTeX 1.40.28 (TeX Live 2025/Debian) in initialization mode, with shell escape disabled and source epoch `1797163200`. Two builds in separate directories produced identical bytes. Both logs were free of missing characters and overfull or underfull boxes. All seven pages were rendered and inspected.

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `bff93969790aec189072c8d9c401da24a0a0702ea7920042278c340468f8440a` |
| `paper.pdf` | `566f4ebf70032d11c6c27ba469abc6bdf00c6b63199c8bb6036e3dd4a41e0ca3` |
