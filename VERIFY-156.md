# PR #156 verification · Exact rooted traces after sparse graph edits

**PASS for the adjacency-only headline under its stated graph promises.** Lean proves the exact output and the uniform subquadratic bound in the indexed record model. The fresh build, all-declaration axiom audit and single-core kernel replay passed. The paper rebuilt byte for byte.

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

Master advanced during verification. Commit `8bdba69638eeb3296ecd4ec64e8c3ba795ccce5a` incorporated `210af353f3d165c5b15d45dde1bf2db48818f9df` on the PR branch. The two shared insertion points in `CONTENTS.md` and `lean/Mathproofs.lean` retain both #154 and #156. The scoped proof directory, its umbrella and the pins compare byte for byte with the fresh build inputs. This is a local verification of the family. Repository-wide CI is separate.

## Manuscript

The [paper](preprints/sparse-edit-rooted-traces/paper.pdf) has **7 pages** and 201,164 bytes. The [reproduction instructions](preprints/sparse-edit-rooted-traces/README.md) use plain pdfTeX 1.40.28 (TeX Live 2025/Debian) in initialization mode, with shell escape disabled and source epoch `1797163200`. Two builds in separate directories produced identical bytes. Both logs were free of missing characters and overfull or underfull boxes. All seven pages were rendered and inspected.

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `bff93969790aec189072c8d9c401da24a0a0702ea7920042278c340468f8440a` |
| `paper.pdf` | `566f4ebf70032d11c6c27ba469abc6bdf00c6b63199c8bb6036e3dd4a41e0ca3` |

## Fresh verification

I built a `git archive` of `431ac24cafdd819b640aa9a0dc7bd0836a7dbe45` with an empty project output directory. No project cache was on the search path. Only the installed toolchain and pinned external libraries were reused. The first isolated build of a prior revision found a dependency on a lemma in the ball-search module. The fix moved `reverse_adj` alongside `adj` in `Walks`. The new archive was checked from the beginning.

| Check | Result |
| --- | --- |
| Lean | 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Compiler | 23 family modules and one umbrella, 2,349 lines, all built with `-DwarningAsError=true` |
| Source scan | Zero occurrences of `sorry`, `admit`, `native_decide`, explicit `axiom` or `unsafe` in scope |
| Axiom audit | 591 constants, including 391 theorem entries from 23 contributing modules. The umbrella contains imports only. The complete union is `propext`, `Classical.choice`, `Quot.sound`. |
| Kernel replay | All 24 modules replayed from imports by `leanchecker --verbose MathProofs.SparseEditRootedTraces`, pinned to CPU 0, exit 0. The replayed module list matched the fresh build list. |

### Reproduction

From the repository root, use Bash with `TC` pointing to the Lean toolchain, `PKGS` to the materialized external package checkouts and `WORK` to a scratch directory on the project volume. The prefix check covers every declaration from the new family, including generated and private names. The audit input lives outside the submitted Lean library. The following scoped recipe uses the same order, pin, disk floor, shared lock and one-core checker as the verification run.

```bash
set -euo pipefail
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
src=431ac24cafdd819b640aa9a0dc7bd0836a7dbe45
fam=MathProofs/SparseEditRootedTraces
git diff --exit-code "$src" HEAD -- "lean/$fam" "lean/$fam.lean"
git diff --exit-code e9abb36cf HEAD -- research/near-double-girth-cycle-counting
git diff --exit-code c29c5cb25 HEAD -- lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
exec 9>>/tmp/dominic-lean-build.lock
flock 9
guard156() {
  df -h / "$WORK"
  test "$(df --output=avail -B1 / | tail -n1)" -gt 107374182400
}
guard156
out=$(mktemp -d "$WORK/trace.XXXXXX")
mkdir -p "$out/build/$fam" "$out/tmp"
git archive "$src" "lean/$fam" "lean/$fam.lean" lean/lean-toolchain \
  lean/lakefile.lean lean/lake-manifest.json | tar -x -C "$out"
cd "$out/lean"
export PATH="$TC/bin:$PATH" TMPDIR="$out/tmp" LEAN_NUM_THREADS=1
export LEAN_PATH="$TC/lib/lean"
for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
  export LEAN_PATH="$PKGS/$p/.lake/build/lib/lean:$LEAN_PATH"
done
export LEAN_PATH="$out/build:$LEAN_PATH"
lean --version
git -C "$PKGS/mathlib" rev-parse HEAD
if grep -nwE 'sorry|admit|native_decide|axiom|unsafe' "$fam/"*.lean "$fam.lean"; then
  exit 1
else
  test "$?" -eq 1
fi
for mod in Walks Split Update Tournament Recovery Mixed Balls Modal Detours \
  Witness Independent Tables Schedule Headline Locality Screen Words Complexity \
  Results Budgets Cycles Lookups VertexWords; do
  guard156
  lean -DwarningAsError=true -R . -o "$out/build/$fam/$mod.olean" "$fam/$mod.lean"
done
guard156
lean -DwarningAsError=true -R . -o "$out/build/$fam.olean" "$fam.lean"
cat > Audit.lean <<'LEAN'
import Lean
import MathProofs.SparseEditRootedTraces
open Lean
#eval show MetaM Unit from do
  let env ← getEnv
  let mut m : Std.HashSet Name := {}
  let mut th := 0
  let mut total := 0
  let mut axs : Std.HashSet Name := {}
  for (n, ci) in env.constants.map₁.toList do
    if let some ix := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[ix]!
      if mod.toString.startsWith "MathProofs.SparseEditRootedTraces" then
        m := m.insert mod
        total := total + 1
        if ci.isTheorem then th := th + 1
        for a in ← Lean.collectAxioms n do
          axs := axs.insert a
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "unexpected axiom {a} of {n}"
  IO.println s!"{m.size} contributing modules, {total} constants, {th} theorems, union {axs.toList}"
#print axioms SparseEdit.pure_fast
#print axioms SparseEdit.modal_fast
#print axioms SparseEdit.dependent_fast
#print axioms SparseEdit.independent_fast
#print axioms SparseEdit.bounded_dependent
#print axioms SparseEdit.bounded_modal
#print axioms SparseEdit.bounded_independent
#print axioms SparseEdit.Result.output
#print axioms SparseEdit.word_count
#print axioms SparseEdit.uniform_gain
#print axioms SparseEdit.cycle_iff
#print axioms SparseEdit.high_iff
#print axioms SparseEdit.independent_iff
#print axioms SparseEdit.cached_fits
#print axioms SparseEdit.short_size
#print axioms SparseEdit.visible_size
#check @SparseEdit.pure_fast
#check @SparseEdit.bounded_dependent
#check @SparseEdit.bounded_independent
#check @SparseEdit.bounded_modal
#check @SparseEdit.Result.output
#check @SparseEdit.uniform_gain
#print axioms SparseEdit.slot_cells
LEAN
guard156
lean -DwarningAsError=true Audit.lean
core=$(awk '/Cpus_allowed_list/{print $2}' /proc/self/status | cut -d, -f1 | cut -d- -f1)
guard156
taskset -c "$core" leanchecker --verbose MathProofs.SparseEditRootedTraces
flock -u 9
```
