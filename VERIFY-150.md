# PR #150 verification

**PASS · math-formalize2-150 · 13 December 2026.** Lean proves the direct indexed schedule generates and scores the unchanged maximizing GreedLex word in **`O(q³ log(q+1))` elementary operations on `O(log(N+1))`-bit integers** for nonempty inputs, plus at most cubic preprocessing for a graph presentation. The empty input has a constant bound.

[Preprint](preprints/compressed-jump-number/paper.pdf) · [TeX](preprints/compressed-jump-number/paper.tex) · [Theorem map](lean/docs/compressed-jump-number.md) · [Lean entry point](lean/MathProofs/CompressedJump/Elementary.lean) · [Research dossier](research/reports/2026-11-29-compressed-jump-number/)

## Elementary operation bound · math-formalize2-150

The [headline theorems](lean/MathProofs/CompressedJump/Elementary.lean) are `CompressedJump.Scheduler.Fast.RAM.elementary` and `graph_elementary`. The source is [`651395795277263539c6a1f53773e6c6df6e9cac`](https://github.com/derekblair/math-proofs/commit/651395795277263539c6a1f53773e6c6df6e9cac). The repository umbrella imports this entry point, which reaches the original 56 modules and 29 new modules. The results below supersede the operation-count gap in the previous reports.

### Input, output and work

Take a duplicate-free, exhaustive list of types of a finite partial order and a positive length for each type. Write `q` for the number of types, `N` for their total length, and `ℓ(t) = 1 + Nat.log2 t`, including `ℓ(0) = 1`. The input order of the list breaks the final ties. The graph interface accepts any adjacency matrix whose nonempty paths present the strict order. This is a specification of valid inputs. The executable does not ask for an expanded extension, ranking, factorization, score or runtime certificate.

| Lean result | Guarantee |
| --- | --- |
| [`Fast.direct_eq` and `maximizing`](lean/MathProofs/CompressedJump/FastGeneration.lean) | The direct generator produces the same word as every indexed sequential GreedLex trace. It is feasible and optimal against every feasible word. Its at most `2(4q+10)q` powers have width at most `2q` and exponents at most `N`. The earlier `produce` generator may use different factor boundaries. |
| [`Live.complete`](lean/MathProofs/CompressedJump/LeaderPhase.lean) and [`stages_eq`](lean/MathProofs/CompressedJump/Stages.lean) | A stage uses one full entry comparison or a singleton power, then at most `8q+8` moves through the first exhaustion. Only an exceptional round can avoid both growth and a terminal guard on a fixed tied set. Its successor is stable. A free leader grows its runner group or reaches a terminal guard. From there at most `2m` further nonexhausting choices precede a tie or the end, for `m` top competitors. The suffix loses a distinct type each time. |
| [`sort_cost`](lean/MathProofs/CompressedJump/SortCost.lean) and [`tables_cost`](lean/MathProofs/CompressedJump/TableCost.lean) | Sorting `n ≤ 2^h` items costs at most `4 + nh(64+c)` slots with comparator charge `c`. The offset and pair tables and total length use at most `700(q+1)³` slots, including the work inside both kinds of comparator and both private maxima per pair. |
| [`compute_val` and `compute_cost`](lean/MathProofs/CompressedJump/Compute.lean) | The job returns the direct code and its compressed score in at most **`10000(q+1)³ℓ(q)`** slots. This includes the active tests, entry comparisons, two possible sorts per move, all repeat guards, updates, copies, factor writes, trimming and scoring. |
| [`closure`, `order_spec` and `closure_cost`](lean/MathProofs/CompressedJump/Quotient.lean) | The graph adapter constructs indexed strict and weak comparisons and the cover table for at most **`100(q+1)³`** extra slots. The adapter supplies the computed comparisons to the generator. |
| [`compute_ranges`](lean/MathProofs/CompressedJump/AuditStages.lean), [`table_range` and `score_ranges`](lean/MathProofs/CompressedJump/TableRanges.lean), [`word_bound` and `payload_bound`](lean/MathProofs/CompressedJump/Words.lean) | Every stage and iteration respects the residual bounds, including every partial base debit. Batch divisions use divisors from 1 to `q`, dividends at most `N`, with zero divisor slots skipped. A separate sign and `16+4ℓ(N)` magnitude bits suffice, even for the full work counter. The code payload is `O(q³ log(q+1)+q² log(N+1))` bits plus framing. |

**Cost convention.** [Machine](lean/MathProofs/CompressedJump/Machine.lean) defines the indexed model. A job has a mathematical value and an explicit, compositional instruction schedule. Straight-line charges are lists of elementary slots. A scan includes its end check, control, head and next-pointer reads and the specified body for each cell. Pair-table lookups take two reads. Allocation and initialization are charged separately. Conditional paths can reserve unused slots. Schedules recurse on the actual merge-sort halves, moves, stages and output factors. Their work counts include repeated bodies in full. See [the theorem map](lean/docs/compressed-jump-number.md#indexed-elementary-operations) for the component proofs.

The elementary costs of the primitive blocks are part of this model. Lean checks the scheduled values, their agreement with the literal rule and the bounds on these explicit plans. The statements concern the indexed algorithm. They do not analyze compiler output, evaluation of a persistent function as a chain of closures, construction of the audit object itself, or wall time. No bound here applies to the earlier longest-prefix generator, a separate run of the optional verifier or the minimum and counting algorithms in the dossier.

<details>
<summary>How the elementary charges add up</summary>

Let `n` denote the cached active-set length and `b` a written base length. A pass of length `m` with body charge `c` costs `2+m(5+c)`. A fresh list cell costs one allocation and two writes. Thus a filter costs `2+m(9+c)` with predicate charge `c` and a tournament costs `2+m(10+c)` with comparator charge `c`. Predicate failures and unused comparisons may leave reserved slots idle. Loaded register values such as the two heights of a comparison can be shared. The inventory table at stage entry is preserved in a second buffer. Each further stage receives the exit letter and the debited table. The residual and copy tables can be reused.

| Block | Slots | Work included |
| --- | ---: | --- |
| `pairRow q` | `54+168q` | Construct the two labels, test overlap, locate input indices, generate and filter private candidates, compare depths with pair reads, decide the winner. |
| `activePlan q` | `2+14q+12q²` | Read stocks and scan possible predecessors once per type. |
| `entryPlan n` | `36+46n` | Compare both incoming edges and heights, handle a singleton or exhaustion, create a literal and initialize the loop. |
| `testTick n` | `20+34n` | Check fuel, remove the last type, select a winner and check for exhaustion. |
| `tiedPlan n` | `53+34n` | Scan limits, handle both first-letter choices, find the exit, compare the lists and construct the move. |
| `leaderPlan n` | `58+50n` | Check mode and predecessor, remove the leader, scan limits, reserve both guarded divisions and construct the interleaving. |
| `continueTick b` | `17+15b` | Read the move, debit every base position, find the exit and emit the factor. |
| `scoreFactor b` | `12+30b` | Handle exponent zero, otherwise find the exit and compute both edge sums and the repeated contribution. |

These are separate blocks. A move also charges mode and shape tests and the actual height-group sort, twice in the singleton-top branch. Termination, the last output cell, factor traversal, copying and the outer control are charged in their enclosing plans. A repeated leader is debited at each occurrence in its written base. No loop traverses the exponent. The `row_cost` theorem and the seven additional symbolic equalities in the example file check the table above.

</details>

### Revision and checks

The original [run 49167661777](https://github.com/derekblair/math-proofs/actions/runs/49167661777) and [run 49167657857](https://github.com/derekblair/math-proofs/actions/runs/49167657857) on `cb30f97ed49731e3d879b34992ba8e291c0ac615` were queued at initial inspection. Both were still queued at 22:27 UTC, as were the [first](https://github.com/derekblair/math-proofs/actions/runs/49171974348) and [second](https://github.com/derekblair/math-proofs/actions/runs/49171968389) hosted runs for the final Lean revision. The verdict rests on local checks. Master `1e49bb4800d2efe1569c6ae631a5e3ba70af9b4e` was integrated at `761bbc5258f9c35bbb4a649c1515823b94ed93de`, retaining both proof families in the umbrella and contents. After #153 landed, master `99a35a27571248e3ccaf5b97cd7a66b1d5fb9e48` was integrated at `aef9010335c4748c3c34479ba3d5266412bddb81` with the same union policy. The 85 scoped files, pins and paper were unchanged by that integration. Git hooks remained disabled. The research dossier was unchanged. None of its programs was compiled or executed. This work left PR #150 draft and unmerged.

The verification used the repository pin Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). The nine dependency checkouts matched the manifest, including mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The archived project source matched the worktree. The search path used an initially empty project output directory and only the external package cache. The scope is the transitive import closure of `MathProofs.CompressedJump.Elementary`. The repository-wide umbrella was outside this local build.

| Check on the final source | Result |
| --- | --- |
| Fresh archive, separate empty output directory, `-DwarningAsError=true` | 85 of 85 modules exited 0 |
| Source scan of all 85 modules for `sorry`, `admit`, `native_decide`, explicit axioms and unsafe declarations | Zero matches |
| Full sweep by declaration origin and 113 individual `#print axioms` reports | 2,558 declarations, including 1,732 theorems. Union `[Classical.choice, Quot.sound, propext]`. Zero disallowed axioms |
| Missing-module negative control | Exit 1, no object for `MathProofs.CompressedJump.NoSuchModule` |
| `taskset -c 0 leanchecker --fresh -v MathProofs.CompressedJump.Elementary` | Exit 0. CPU affinity list observed as `0` |
| Supplemental `Examples.lean` in Lean’s editor, warnings fatal | No errors or warnings, 44 guards, theorem-map example and seven symbolic block cost identities |
| Shared lock and space | `flock /tmp/dominic-lean-build.lock` during builds. Minimum observed root availability in the final run was 122,176,430,080 bytes, above the 100 GiB guard |

The first archive run was interrupted by signal 15 after 38 successful modules. On resumption the separate-module compiler exposed a proof relying on simultaneous splitting of two matches in `StageJobs.stage_val`. Splitting explicitly on the common selected letter fixed this. The final revision was rebuilt from the beginning in a new output directory.

The first scratch example run found unqualified constructors, shadowed constructor names and a one-slot omission in a proposed check for the leader block. The corrected check is `58+50n`. Only the example file and its table above needed that correction. The bound and the separately compiled source remained unchanged. Two subsequent command-line attempts ended with signal 15 while waiting for the shared build lock, before the compiler started. I withdrew a third wait and used an in-memory editor check for this supplementary file. The full 85-module build, axiom audit and kernel replay above were separate command-line checks.

I checked the exact listing below (SHA-256 `1dd1d8f621b579fd5f480115ac7ce7c563102f04b6c52cad96e39d6738916c20`, including its final newline) against the fresh objects with `LEAN_NUM_THREADS=1 lean -DwarningAsError=true --server`. The editor request `textDocument/waitForDiagnostics` yielded only three information messages. The client saved diagnostics before server shutdown, rejected any errors or warnings and checked both slot totals. The server and client exited 0. No objects were built by that check. The last command in the reproduction recipe is the standalone equivalent for the examples.

The guards include the empty quotient, a total order, the cover test for a three-vertex path, two incomparable types, a change of active set after exhausting a predecessor and four incomparable types. The latter test includes all 256 vectors in `{1,2,4,7}⁴` plus large mixed, dominant and tied inputs. The four-type phase example recovers `cacacabdbd` at scale 1. It checks score `10n−1` and the compressed GreedLex trace at both scales `n=1` and `n=10^100`.

The three `#eval` commands returned the following two scheduled costs in that order, followed by the large example's code and score.

```text
20632
21201
([([PhaseTrial.T.c], 1),
  ([PhaseTrial.T.a], 1),
  ([PhaseTrial.T.c, PhaseTrial.T.a],
   29999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998),
  ([PhaseTrial.T.c], 1),
  ([PhaseTrial.T.a], 1),
  ([PhaseTrial.T.b], 1),
  ([PhaseTrial.T.d], 1),
  ([PhaseTrial.T.b, PhaseTrial.T.d],
   19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998),
  ([PhaseTrial.T.b], 1),
  ([PhaseTrial.T.d], 1)],
 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
```

<details>
<summary>Reproduce the elementary-bound build, audit, kernel replay and examples</summary>

Start at the worktree root and choose a fresh, empty workshop directory `S`. Save the two Lean listings as `Axioms.lean` and `Examples.lean` in it. The commands below use the local pinned dependency cache and serialize the run with other builds on dominic.

```bash
set -euo pipefail
git_safe() { command git -c core.hooksPath=/dev/null "$@"; }
exec 9>/tmp/dominic-lean-build.lock
flock 9
space_guard() {
  df -B1 --output=avail / "$S"
  test "$(df -B1 --output=avail / | tail -1)" -gt 107374182400
}
space_guard
P=$(realpath ../math-verify-138-agy/lean/.lake/packages)
D=MathProofs/CompressedJump
mkdir -p "$S/tree" "$S/out/$D"
git_safe archive 651395795277263539c6a1f53773e6c6df6e9cac lean/MathProofs/CompressedJump \
  lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json | tar -xf - -C "$S/tree"
diff -r "$S/tree/lean/$D" "lean/$D"
BASE=$(printf '%s:' "$P"/*/.lake/build/lib/lean)
export TMPDIR="$S" LEAN_NUM_THREADS=2
export LEAN_PATH="$S/out:${BASE%:}"
cd "$S/tree/lean"
for m in Basic Interval Power Runs Pairs Alternate Blocks Priority Sample Target Cut Certified TwoChains Ranks Greedy Signatures Literal Expansion Padding Compression Batch Sequential Trace Depth CheckTrace Round Layer Rounds Dominant Phase Exact Preview Limit Frontier Longest Parse Generate Schedule Solve Private Pool Compare Produce Order Magnitudes Division Query Ledger Checks Accounting Bulk Stride Direct Events Terminal Main PriorityOrder TopOrder Engine PhaseState PowerMove TiePhase NearPhase LeaderMove LeaderPhase Entry Stage Stages FastGeneration Machine SortCost TableJobs TableCost MoveJobs LoopJobs StageJobs TraceJobs Compute Ranges Balances AuditStages TableRanges Quotient Words Elementary; do
  space_guard
  lean -DwarningAsError=true -o "$S/out/$D/$m.olean" "$D/$m.lean"
done
space_guard
lean -DwarningAsError=true "$S/Axioms.lean"
export LEAN_NUM_THREADS=1
control=0
taskset -c 0 leanchecker MathProofs.CompressedJump.NoSuchModule || control=$?
test "$control" = 1
space_guard
taskset -c 0 leanchecker --fresh -v MathProofs.CompressedJump.Elementary

space_guard
lean -DwarningAsError=true "$S/Examples.lean"
```

`Axioms.lean`

```lean
import Lean
import MathProofs.CompressedJump.Elementary

open Lean
#eval show MetaM Unit from do
  let env ← getEnv
  let mut mods : Std.HashSet Name := {}
  let mut checked := 0
  let mut theorems := 0
  let mut used : Std.HashSet Name := {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    unless (`MathProofs.CompressedJump).isPrefixOf m do continue
    mods := mods.insert m
    checked := checked + 1
    if let .thmInfo _ := ci then theorems := theorems + 1
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "unexpected axiom {a} in {n}"
      used := used.insert a
  IO.println s!"{mods.size} modules, {checked} declarations, {theorems} theorems"
  IO.println s!"Axiom union {used.toList.mergeSort (fun a b => a.toString < b.toString)}"
  unless mods.size == 85 do throwError "unexpected module count"
  IO.println "Disallowed axioms 0"

#print axioms CompressedJump.spectrum
#print axioms CompressedJump.bounded_witness
#print axioms CompressedJump.minimum_iff
#print axioms CompressedJump.support_interval
#print axioms CompressedJump.interval
#print axioms CompressedJump.repair
#print axioms CompressedJump.compress
#print axioms CompressedJump.compact_iff
#print axioms CompressedJump.pack_free
#print axioms CompressedJump.Pairs.pair_up
#print axioms CompressedJump.Pairs.reassemble
#print axioms CompressedJump.verify_iff
#print axioms CompressedJump.scan_eq
#print axioms CompressedJump.sample
#print axioms CompressedJump.small_bracket
#print axioms CompressedJump.small_target
#print axioms CompressedJump.target_code
#print axioms CompressedJump.quotient_target
#print axioms CompressedJump.Cut.upper
#print axioms CompressedJump.certify_sound
#print axioms CompressedJump.certified_targets
#print axioms CompressedJump.alternating_maximum
#print axioms CompressedJump.Priority.yank
#print axioms CompressedJump.Priority.greedy_maximum
#print axioms CompressedJump.Priority.exists_ranking
#print axioms CompressedJump.Priority.literal_optimum
#print axioms CompressedJump.expanded_optimum
#print axioms CompressedJump.Priority.lex_maximum
#print axioms CompressedJump.Priority.Sequential.depth_order
#print axioms CompressedJump.Priority.Sequential.overlap
#print axioms CompressedJump.Priority.exists_sequential
#print axioms CompressedJump.Batch.Offsets.cover
#print axioms CompressedJump.Batch.exists_offsets
#print axioms CompressedJump.Batch.same_depth
#print axioms CompressedJump.Batch.test_iff
#print axioms CompressedJump.Batch.tests_iff
#print axioms CompressedJump.Batch.trace_iff
#print axioms CompressedJump.Batch.trace_maximum
#print axioms CompressedJump.Batch.exact_traces
#print axioms CompressedJump.Batch.check_correct
#print axioms CompressedJump.Batch.checked_traces
#print axioms CompressedJump.greedy_generation
#print axioms CompressedJump.Scheduler.stable
#print axioms CompressedJump.Scheduler.extract
#print axioms CompressedJump.Scheduler.layers
#print axioms CompressedJump.Scheduler.split_leader
#print axioms CompressedJump.Scheduler.pack_walk
#print axioms CompressedJump.Scheduler.pack_run
#print axioms CompressedJump.Scheduler.exact_code
#print axioms CompressedJump.Scheduler.prefix_run
#print axioms CompressedJump.Scheduler.preview_eq
#print axioms CompressedJump.Scheduler.accepts_iff
#print axioms CompressedJump.Scheduler.deadline_divisor
#print axioms CompressedJump.Scheduler.bound_upper
#print axioms CompressedJump.Scheduler.bound_lower
#print axioms CompressedJump.Scheduler.exponent_spec
#print axioms CompressedJump.Scheduler.longest_spec
#print axioms CompressedJump.Scheduler.emit_suffix
#print axioms CompressedJump.Scheduler.generate_eq
#print axioms CompressedJump.Scheduler.solve_eq
#print axioms CompressedJump.Scheduler.heights_eq
#print axioms CompressedJump.Scheduler.duel_spec
#print axioms CompressedJump.Scheduler.winner
#print axioms CompressedJump.Scheduler.bits_eq
#print axioms CompressedJump.Scheduler.indexed_greedy
#print axioms CompressedJump.Scheduler.produce_eq
#check @CompressedJump.greedy_generation
#check @CompressedJump.Scheduler.produce
#print axioms CompressedJump.Scheduler.input_bounds
#print axioms CompressedJump.Scheduler.Work.stock_eq
#print axioms CompressedJump.Scheduler.Work.comparisons_eq
#print axioms CompressedJump.Scheduler.Work.comparisons_bound
#print axioms CompressedJump.Scheduler.Work.rows_bound
#print axioms CompressedJump.Scheduler.Work.evaluate_eq
#print axioms CompressedJump.Scheduler.Work.preserves
#print axioms CompressedJump.Scheduler.Work.audit_eq
#print axioms CompressedJump.Scheduler.Work.audit_budget
#print axioms CompressedJump.Scheduler.Work.check_indices
#print axioms CompressedJump.Scheduler.Work.letters_le
#print axioms CompressedJump.Scheduler.Work.trial_product
#print axioms CompressedJump.Scheduler.Work.accounting
#print axioms CompressedJump.Scheduler.Work.measured_spec
#check @CompressedJump.Scheduler.Work.measured_spec
#print axioms CompressedJump.Scheduler.Bulk.rounds_iff
#print axioms CompressedJump.Scheduler.Bulk.repeat_round
#print axioms CompressedJump.Scheduler.Bulk.gap_exact
#print axioms CompressedJump.Scheduler.Bulk.gap_divisor
#print axioms CompressedJump.Scheduler.Bulk.dominant
#print axioms CompressedJump.Scheduler.Bulk.paired_iff
#print axioms CompressedJump.Scheduler.Bulk.leaves_paired
#print axioms CompressedJump.Scheduler.Bulk.to_run
#print axioms CompressedJump.Scheduler.Bulk.tied_prefix
#print axioms CompressedJump.Scheduler.Bulk.paired_prefix
#print axioms CompressedJump.Scheduler.Bulk.tied_end
#print axioms CompressedJump.Scheduler.Bulk.paired_end
#print axioms CompressedJump.Scheduler.Bulk.growth
#print axioms CompressedJump.Scheduler.Bulk.tied_short
#print axioms CompressedJump.Scheduler.Bulk.dominant_short
#print axioms CompressedJump.Scheduler.Fast.direct_eq
#print axioms CompressedJump.Scheduler.Fast.maximizing
#print axioms CompressedJump.Scheduler.Fast.Live.complete
#print axioms CompressedJump.Scheduler.Fast.Live.tied
#print axioms CompressedJump.Scheduler.Fast.Live.leader
#print axioms CompressedJump.Scheduler.Fast.stage_eq
#print axioms CompressedJump.Scheduler.Fast.stages_eq
#print axioms CompressedJump.Scheduler.Fast.RAM.sort_cost
#print axioms CompressedJump.Scheduler.Fast.RAM.tables_cost
#print axioms CompressedJump.Scheduler.Fast.RAM.loop_cost
#print axioms CompressedJump.Scheduler.Fast.RAM.compute_cost
#print axioms CompressedJump.Scheduler.Fast.RAM.compute_val
#print axioms CompressedJump.Scheduler.Fast.RAM.order_spec
#print axioms CompressedJump.Scheduler.Fast.RAM.closure_cost
#print axioms CompressedJump.Scheduler.Fast.RAM.word_bound
#print axioms CompressedJump.Scheduler.Fast.RAM.compute_ranges
#print axioms CompressedJump.Scheduler.Fast.RAM.elementary
#print axioms CompressedJump.Scheduler.Fast.RAM.graph_elementary
#check @CompressedJump.Scheduler.Fast.RAM.elementary
#check @CompressedJump.Scheduler.Fast.RAM.graph_elementary
#check @CompressedJump.spectrum
#check @CompressedJump.Batch.checked_traces
```

`Examples.lean`

```lean
import MathProofs.CompressedJump.Elementary

open CompressedJump
namespace Trial
inductive T where
  | x | y
  deriving DecidableEq
open T
instance : PartialOrder T where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h
instance : DecidableLE T := fun a b => inferInstanceAs (Decidable (a = b))
instance : DecidableLT T := fun a b =>
  isFalse (fun h => h.2 (Eq.symm (show a = b from h.1)))

def n : Nat := 10^100
def L (a : T) := if a = x then n+2 else n
def u := [x,y]
def h (_ : T) := 0
def tie (b a : T) := decide (a = x ∨ b = y)
def good : Code T := [([x,y],n),([x],2)]
def zeroes : Code T := [([],n),([x],0)] ++ good
def other : Code T := [([y,x],n),([x],2)]
def cut : Cut T := ⟨fun a => decide (a = y),fun _ => none⟩

#guard verify u L (2*n) good
#guard !verify u L (2*n-1) good
#guard verify u L (2*n-1) other
#guard Batch.check u h tie L (2*n) good
#guard Batch.check u h tie L (2*n) zeroes
#guard !Batch.check u h tie L (2*n-1) other
#guard certify u L good cut
#guard !certify u L other cut
#guard !verify u L (2*n) [([x,y],n),([x],1)]
#guard verify u (fun _ => 0) 0 []

open Scheduler
attribute [local instance] Scheduler.labelLT
#guard produce u L == good
#guard scan none (produce u L) == 2*n
#guard verify u L (2*n) (produce u L)
#guard let o := heights u L
       let t := bits u L o
       Batch.check u o (fun a b => t (a,b)) L (2*n) (produce u L)
#guard produce u (fun _ => n) == [([y,x],n)]
#guard produce [y,x] (fun _ => n) == [([x,y],n)]
#guard produce ([] : List Nat) (fun _ => 1) == []
#guard verify [1,2,3] (fun _ => n) 0 (produce [1,2,3] (fun _ => n))
end Trial
namespace PhaseTrial
inductive T where
  | a | b | c | d
  deriving DecidableEq, Repr
open T
def le (x y : T) := x = y ∨ (x = a ∨ x = c) ∧ y = d
instance : PartialOrder T where
  le := le
  le_refl := fun _ => .inl rfl
  le_trans := by
    intro x y z h k
    change le x y at h
    change le y z at k
    unfold le at *
    grind
  le_antisymm := by
    intro x y h k
    change le x y at h
    change le y x at k
    unfold le at *
    grind
instance : DecidableLE T := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ (x = a ∨ x = c) ∧ y = d))
instance : DecidableLT T := fun x y =>
  decidable_of_iff (x ≤ y ∧ ¬y ≤ x) lt_iff_le_not_ge.symm
open Scheduler
def u := [a,b,c,d]
def lengths (n : Nat) (x : T) := if x = a ∨ x = c then 3*n else 2*n
def code (n : Nat) := produce u (lengths n)
attribute [local instance] Scheduler.labelLT
def good (n : Nat) :=
  let h := heights u (lengths n)
  let t := bits u (lengths n) h
  Batch.check u h (fun x y => t (x,y)) (lengths n) (scan none (code n)) (code n)
#guard good 1
#guard good Trial.n
#guard decode (code 1) == [c,a,c,a,c,a,b,d,b,d]
#guard code Trial.n == [([c,a],3*Trial.n),([b,d],2*Trial.n)]
#guard scan none (code Trial.n) == 10*Trial.n - 1
#guard (Work.measured u (lengths Trial.n)).1 == code Trial.n
#guard Bulk.gapLimit Trial.n 3 9 == 3
#guard Bulk.gapLimit Trial.n 1 2 == Trial.n
#guard Bulk.gapLimit Trial.n 1 1 == 0
end PhaseTrial

open CompressedJump CompressedJump.Scheduler

variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
attribute [local instance] Scheduler.labelLT

def generateAndCheck (types : List α) (L : α → Nat) :=
  let h := heights types L
  let t := bits types L h
  let c := Fast.direct types L
  let value := scan none c
  (c, value, Batch.check types h (fun x y => t (x,y)) L value c)

open CompressedJump.Scheduler.Fast
namespace Trial
#guard (RAM.compute u L).val.2 == 2*n
#guard (RAM.compute u L).work ≤ RAM.bound u.length
#guard (RAM.compute u (fun _ => n)).val.1 == direct u (fun _ => n)
#guard (RAM.compute ([] : List Nat) (fun _ => 1)).val == ([],0)
#guard verify u L (2*n) (direct u L)
#guard scan none (direct [T.x,T.y] (fun _ => n)) == 2*n-1
#guard scan none (direct [T.x,T.y] (fun a => if a = T.x then 9*n else n)) == 2*n
#guard (RAM.compute [1,2,3] (fun _ => n)).val.2 == 0
#guard (RAM.orders [0,1,2] (fun a b => a+1 == b)).val.lt 0 2
#guard !(RAM.orders [0,1,2] (fun a b => a+1 == b)).val.covers 0 2
end Trial

namespace PhaseTrial
def fastCheck (n : Nat) :=
  let L := lengths n
  let h := heights u L
  let t := bits u L h
  let j := RAM.compute u L
  (j.val.1 == direct u L) && (j.val.2 == 10*n-1) && decide (j.work ≤ RAM.bound u.length) &&
    Batch.check u h (fun x y => t (x,y)) L j.val.2 j.val.1
#guard fastCheck 1
#guard fastCheck Trial.n
#guard decode (direct u (lengths 1)) == [T.c,T.a,T.c,T.a,T.c,T.a,T.b,T.d,T.b,T.d]
#eval (RAM.compute u (lengths 1)).work
#eval (RAM.compute u (lengths Trial.n)).work
#eval (RAM.compute u (lengths Trial.n)).val
end PhaseTrial

namespace WideTrial
inductive T where
  | a | b | c | d
  deriving DecidableEq, Repr
open T
instance : PartialOrder T where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h
instance : DecidableLE T := fun x y => inferInstanceAs (Decidable (x = y))
instance : DecidableLT T := fun x y =>
  isFalse (fun h => h.2 (Eq.symm (show x = y from h.1)))
def u := [a,b,c,d]
def trial (i j k m : Nat) :=
  let L : T → Nat := fun x => match x with
    | a => i
    | b => j
    | c => k
    | d => m
  let t := RAM.compute u L
  let h := heights u L
  let cmp := bits u L h
  decide (t.work ≤ RAM.bound u.length) &&
    Batch.check u h (fun x y => cmp (x,y)) L t.val.2 t.val.1
def samples := [1,2,4,7]
#guard samples.all fun i => samples.all fun j => samples.all fun k =>
       samples.all fun m => trial i j k m
#guard trial (9*Trial.n) (3*Trial.n) (3*Trial.n) (2*Trial.n)
#guard trial (4*Trial.n) (3*Trial.n) (3*Trial.n) (2*Trial.n)
#guard trial Trial.n Trial.n Trial.n Trial.n
end WideTrial

namespace CompressedJump.Scheduler.Fast.RAM
example (n : Nat) : cost (activePlan n) = 2+14*n+12*(n*n) := by
  simp only [activePlan,select,relation,cons,cost,pass_cost,List.length_cons,List.length_nil]
  grind

example (n : Nat) : cost (entryPlan n) = 36+46*n := by
  simp only [entryPlan,edgeRead,relation,tournament,compareValues,heightRead,lengthOf,
    outputFactor,cons,payBase,update,cost,pass_cost,List.length_cons,List.length_nil]
  omega

example (n : Nat) : cost (testTick n) = 20+34*n := by
  simp only [testTick,nextLetter,eraseOne,tournament,compareValues,heightRead,relation,
    cons,literal,makeMove,cost,pass_cost,List.length_cons,List.length_nil]
  omega

example (n : Nat) : cost (tiedPlan n) = 53+34*n := by
  simp only [tiedPlan,roundLimit,heightRead,exitBase,swapFirst,literal,makeMove,
    cons,cost,pass_cost,List.length_cons,List.length_nil]
  omega

example (n : Nat) : cost (leaderPlan n) = 58+50*n := by
  simp only [leaderPlan,pairedLimit,lengthOf,roundLimit,weavePlan,eraseOne,heightRead,
    literal,makeMove,cons,cost,pass_cost,List.length_cons,List.length_nil]
  omega

example (b : Nat) : cost (continueTick b) = 17+15*b := by
  simp only [continueTick,payBase,exitBase,update,outputFactor,cons,cost,pass_cost,
    List.length_cons,List.length_nil]
  omega

example (b : Nat) : cost (scoreFactor b) = 12+30*b := by
  simp only [scoreFactor,scoreBase,exitBase,edgeRead,relation,pass_cost,
    cost,List.length_cons,List.length_nil]
  omega
end CompressedJump.Scheduler.Fast.RAM
```

</details>

### Paper

[Revision `eea22a70939a93f3651b6b8d72fe79dfde2ec390`](https://github.com/derekblair/math-proofs/commit/eea22a70939a93f3651b6b8d72fe79dfde2ec390) contains the matching source and PDF. Theorem 4 and Sections 13–15 give the stopping argument, cost model and elementary operation proof. The previous cut certificate is now Theorem 5. Two runs of plain pdfTeX 1.40.28 with `-no-shell-escape -interaction=nonstopmode -halt-on-error` reproduced both hashes. There were no overfull or underfull boxes, missing characters or TeX errors. The PDF has 17 US Letter pages and 240,887 bytes. I inspected the text and all 17 rendered pages.

```text
539ed8a254901a22e55854395719a735cc7292948e3f1878bcb7c3dff0385a60  paper.tex
59cd79f965f3c0ebfb50daa4af6a34d6059ddaeed72998ada21e517d1ba06a2e  paper.pdf
```

---

## Historical verification at cb30f97ed

The following report records the previous generator and its 56-module verification. Its verdict and paper hashes apply to that revision.

Source revision [`d76c1058dd1ad005f4ca7af8224c809b221bf0a4`](https://github.com/derekblair/math-proofs/commit/d76c1058dd1ad005f4ca7af8224c809b221bf0a4) on `research/compressed-jump-number` contains the 56 scoped modules. The starting revision was `fb53634285d5f0f03aceccd91840dfbc26179ad7`. Both hosted checks on that revision were queued on the first inspection. [Run 49161847790](https://github.com/derekblair/math-proofs/actions/runs/49161847790) and [run 49161850347](https://github.com/derekblair/math-proofs/actions/runs/49161850347) were still queued at 21:41 UTC. The local build below is independent of those runs. Master `f0a66022fe9b7eec848bc0075aabe561c883d7dc` was already an ancestor. No further integration was needed. Git hooks remained disabled. There are no successor changes in the research dossier. None of its programs was executed or compiled. PR #150 remains a draft and unmerged.

### What changed

Let `q` be the number of types, `N` the sum of their positive lengths, `B = 2q` and `f = 2(4q+10)q`. The list of types enumerates the finite partial order exactly once. Its order supplies the final tie break. A larger index wins when strict successor sets agree. Empty input is included.

| Claim | Scope of the Lean proof |
| --- | --- |
| Generate and maximize | [`greedy_generation`](lean/MathProofs/CompressedJump/Main.lean) proves feasibility, sequential labelling, the literal greedy property, optimal score against every feasible word, and `Small q N` for the returned code. [`Scheduler.produce_eq`](lean/MathProofs/CompressedJump/Produce.lean) proves word equality for **every** greedy trace with that tie convention. No ranks, heights, trace or optimum are inputs. |
| Build quotient keys | [`heights_eq`](lean/MathProofs/CompressedJump/Solve.lean) and [`bits_eq`](lean/MathProofs/CompressedJump/Compare.lean) prove the two tables correct. At first common depth, use at most one candidate per type for the highest private successor on each side. Every recursive comparison uses a lower depth. The large positional ranks are proof witnesses only. |
| Preserve the sequence | [`exact_code`](lean/MathProofs/CompressedJump/Exact.lean) bounds **any** sequential greedy word by `(4q+10)q` factors of width `B`. The proof separates first choices and exhaustions, stable rounds and interleaved competitors. This is distinct from the earlier, potentially rearranged, width-2 witness at each score. |
| Find the code without expanding | [`exponent_spec`](lean/MathProofs/CompressedJump/Frontier.lean) reduces each maximal exponent to capacity and affine deadlines plus three trials. [`emit_suffix`](lean/MathProofs/CompressedJump/Generate.lean) consumes any reference factor in at most two longest-prefix steps, even after a cut inside a power. [`generate_eq`](lean/MathProofs/CompressedJump/Schedule.lean) gives at most `f` factors of width `B` and exponents at most `N`. |
| Direct scheduler | [`tied_prefix` and `paired_prefix`](lean/MathProofs/CompressedJump/Direct.lean) prove that the local batches in the [draft](research/reports/2026-11-29-compressed-jump-number/jump-compressed-greedlex.md) are true prefixes under their stated entry and round-order hypotheses. [`gap_exact`](lean/MathProofs/CompressedJump/Stride.lean) proves the exact strict gap test. For `m > 1` competitors and gap `G > m`, the limit is `1 + floor((G−m−1)/(m−1))`. [`paired_end` and `growth`](lean/MathProofs/CompressedJump/Events.lean) prove the growth or terminal alternatives. [`dominant_short`](lean/MathProofs/CompressedJump/Terminal.lean) bounds the terminal part by `2m` further steps to a tie or the end of the nonexhausting prefix. |

### Resource accounting and remaining gap

[`Scheduler.Work.measured_spec`](lean/MathProofs/CompressedJump/Accounting.lean) proves equality between the instrumented and uninstrumented **longest-prefix** generators. Each iteration takes one preview, tries all widths up to `B`, and either emits a factor or stops. The following are whole-run upper bounds, including scheduled trials that short circuiting may skip.

| Quantity | Bound |
| --- | ---: |
| Exponent queries | `fB` |
| Scheduled power tests | `3fB` |
| Letters in those tests | `12fB²` |
| Capacity and comparison rows | `fB(B+1)q` |
| Nonzero divisors | at most `B` in value |
| Dividends | at most `N+B` |
| Trial-index products with base counts | at most `(N+1)B` |

The initial heights satisfy `h(x)+L(x) ≤ N` and `q ≤ N`. These operands fit in logarithmically many bits. A zero divisor skips division. A choice can search the active set, and an activity check can scan the order. The row bound is quintic in `q`. Counting exponent queries alone would miss this work. No theorem here charges every elementary comparison, arithmetic operation, table access, sort or update. In particular the local direct batching results still need a complete costed schedule covering all phase transitions. **The draft's `O(q³ log(q+1))` elementary operation bound on `O(log(N+1))`-bit integers plus cubic quotient preprocessing is neither established nor refuted.** The prior record's separate claims about cut tightness, interpolation time, treewidth and counting retain their earlier scope.

### Successor verification

The 56-module build used repository pin Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and all nine dependency revisions matched `lean/lake-manifest.json`, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. I compared the archived sources with the worktree, checked that the compile order respects the imports, and confirmed that `Main` reaches every scoped module. The verification covers this family. The repository-wide umbrella was outside the local build.

| Check | Result |
| --- | --- |
| Clean archive, separate empty output path, `-DwarningAsError=true` | 56 of 56 compiles exited 0 |
| Scoped search for `sorry`, `admit`, `native_decide`, explicit axioms and unsafe declarations | 0 matches in 56 files |
| Imported declarations by module of origin | 1,591 declarations including 1,156 theorems |
| Full dependency sweep and 95 individual `#print axioms` reports | Exit 0. Union `[Classical.choice, Quot.sound, propext]`. Disallowed axioms 0 |
| Missing-module control | Exit 1 with the expected missing object error |
| `taskset -c 0 leanchecker --fresh -v MathProofs.CompressedJump.Main` | Exit 0. Verified CPU affinity list `0` |
| Pinned scratch `Examples.lean` with warnings fatal | Exit 0. All 27 guards passed and the theorem-map example compiled |
| Disk and concurrency | `flock /tmp/dominic-lean-build.lock` held for each build. Lowest observed free root space 122186735616 bytes, above the 100 GiB guard |

The 44-module generator and 51-module accounting milestones also passed separate clean builds, axiom audits, single-core replays and their example checks. The final queued lock wait was interrupted once before compilation started. The retry used the same Git archive and an empty output directory.

The final example file tests the previous verifiers, the generator and the direct gap cutoffs. With incomparable types of lengths `n+2` and `n` it checks score `2n` at `n = 10^100`. Reversing the enumeration at equal lengths reverses the first choice. On four types with only `a < d` and `c < d`, lengths `3n,2n,3n,2n` give `(ca)^(3n) (bd)^(2n)` and score `10n−1`. The test expands only the `n = 1` version of that word. The large case uses the code, the score scan and the Boolean checker.

<details>
<summary>Reproduce the clean build and axiom audit</summary>

Use a new empty workshop directory `S`, save the two scratch Lean files below there, and start at the worktree root. The package directory supplies only the nine pinned dependencies. The compiler search path excludes older project objects.

```bash
set -euo pipefail
git_safe() { command git -c core.hooksPath=/dev/null "$@"; }
exec 9>/tmp/dominic-lean-build.lock
flock 9
space_guard() {
  df -B1 --output=avail / "$S"
  test "$(df -B1 --output=avail / | tail -1)" -gt 107374182400
}
space_guard
P=$(realpath ../math-verify-138-agy/lean/.lake/packages)
D=MathProofs/CompressedJump
mkdir -p "$S/tree" "$S/out/$D"
git_safe archive d76c1058dd1ad005f4ca7af8224c809b221bf0a4 lean/MathProofs/CompressedJump \
  lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json | tar -xf - -C "$S/tree"
diff -r "$S/tree/lean/$D" "lean/$D"
BASE=$(printf '%s:' "$P"/*/.lake/build/lib/lean)
export TMPDIR="$S" LEAN_NUM_THREADS=2
export LEAN_PATH="$S/out:${BASE%:}"
cd "$S/tree/lean"
for m in Basic Interval Power Runs Pairs Alternate Blocks Priority Sample Target Cut Certified TwoChains Ranks Greedy Signatures Literal Expansion Padding Compression Batch Sequential Trace Depth CheckTrace Round Layer Rounds Dominant Phase Exact Preview Limit Frontier Longest Parse Generate Schedule Solve Private Pool Compare Produce Order Magnitudes Division Query Ledger Checks Accounting Bulk Stride Direct Events Terminal Main; do
  space_guard
  lean -DwarningAsError=true -o "$S/out/$D/$m.olean" "$D/$m.lean"
done
space_guard
lean -DwarningAsError=true "$S/Axioms.lean"
export LEAN_NUM_THREADS=1
control=0
taskset -c 0 leanchecker MathProofs.CompressedJump.NoSuchModule || control=$?
test "$control" = 1
space_guard
taskset -c 0 leanchecker --fresh -v MathProofs.CompressedJump.Main

space_guard
lean -DwarningAsError=true "$S/Examples.lean"
```

`Axioms.lean` inspects declarations by origin module, including generated declarations, and rejects any other axiom.

```lean
import Lean
import MathProofs.CompressedJump.Main

open Lean
#eval show MetaM Unit from do
  let env ← getEnv
  let mut mods : Std.HashSet Name := {}
  let mut checked := 0
  let mut theorems := 0
  let mut used : Std.HashSet Name := {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    unless (`MathProofs.CompressedJump).isPrefixOf m do continue
    mods := mods.insert m
    checked := checked + 1
    if let .thmInfo _ := ci then theorems := theorems + 1
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "unexpected axiom {a} in {n}"
      used := used.insert a
  IO.println s!"{mods.size} modules, {checked} declarations, {theorems} theorems"
  IO.println s!"Axiom union {used.toList.mergeSort (fun a b => a.toString < b.toString)}"
  unless mods.size == 56 do throwError "unexpected module count"
  IO.println "Disallowed axioms 0"

#print axioms CompressedJump.spectrum
#print axioms CompressedJump.bounded_witness
#print axioms CompressedJump.minimum_iff
#print axioms CompressedJump.support_interval
#print axioms CompressedJump.interval
#print axioms CompressedJump.repair
#print axioms CompressedJump.compress
#print axioms CompressedJump.compact_iff
#print axioms CompressedJump.pack_free
#print axioms CompressedJump.Pairs.pair_up
#print axioms CompressedJump.Pairs.reassemble
#print axioms CompressedJump.verify_iff
#print axioms CompressedJump.scan_eq
#print axioms CompressedJump.sample
#print axioms CompressedJump.small_bracket
#print axioms CompressedJump.small_target
#print axioms CompressedJump.target_code
#print axioms CompressedJump.quotient_target
#print axioms CompressedJump.Cut.upper
#print axioms CompressedJump.certify_sound
#print axioms CompressedJump.certified_targets
#print axioms CompressedJump.alternating_maximum
#print axioms CompressedJump.Priority.yank
#print axioms CompressedJump.Priority.greedy_maximum
#print axioms CompressedJump.Priority.exists_ranking
#print axioms CompressedJump.Priority.literal_optimum
#print axioms CompressedJump.expanded_optimum
#print axioms CompressedJump.Priority.lex_maximum
#print axioms CompressedJump.Priority.Sequential.depth_order
#print axioms CompressedJump.Priority.Sequential.overlap
#print axioms CompressedJump.Priority.exists_sequential
#print axioms CompressedJump.Batch.Offsets.cover
#print axioms CompressedJump.Batch.exists_offsets
#print axioms CompressedJump.Batch.same_depth
#print axioms CompressedJump.Batch.test_iff
#print axioms CompressedJump.Batch.tests_iff
#print axioms CompressedJump.Batch.trace_iff
#print axioms CompressedJump.Batch.trace_maximum
#print axioms CompressedJump.Batch.exact_traces
#print axioms CompressedJump.Batch.check_correct
#print axioms CompressedJump.Batch.checked_traces
#print axioms CompressedJump.greedy_generation
#print axioms CompressedJump.Scheduler.stable
#print axioms CompressedJump.Scheduler.extract
#print axioms CompressedJump.Scheduler.layers
#print axioms CompressedJump.Scheduler.split_leader
#print axioms CompressedJump.Scheduler.pack_walk
#print axioms CompressedJump.Scheduler.pack_run
#print axioms CompressedJump.Scheduler.exact_code
#print axioms CompressedJump.Scheduler.prefix_run
#print axioms CompressedJump.Scheduler.preview_eq
#print axioms CompressedJump.Scheduler.accepts_iff
#print axioms CompressedJump.Scheduler.deadline_divisor
#print axioms CompressedJump.Scheduler.bound_upper
#print axioms CompressedJump.Scheduler.bound_lower
#print axioms CompressedJump.Scheduler.exponent_spec
#print axioms CompressedJump.Scheduler.longest_spec
#print axioms CompressedJump.Scheduler.emit_suffix
#print axioms CompressedJump.Scheduler.generate_eq
#print axioms CompressedJump.Scheduler.solve_eq
#print axioms CompressedJump.Scheduler.heights_eq
#print axioms CompressedJump.Scheduler.duel_spec
#print axioms CompressedJump.Scheduler.winner
#print axioms CompressedJump.Scheduler.bits_eq
#print axioms CompressedJump.Scheduler.indexed_greedy
#print axioms CompressedJump.Scheduler.produce_eq
#check @CompressedJump.greedy_generation
#check @CompressedJump.Scheduler.produce
#print axioms CompressedJump.Scheduler.input_bounds
#print axioms CompressedJump.Scheduler.Work.stock_eq
#print axioms CompressedJump.Scheduler.Work.comparisons_eq
#print axioms CompressedJump.Scheduler.Work.comparisons_bound
#print axioms CompressedJump.Scheduler.Work.rows_bound
#print axioms CompressedJump.Scheduler.Work.evaluate_eq
#print axioms CompressedJump.Scheduler.Work.preserves
#print axioms CompressedJump.Scheduler.Work.audit_eq
#print axioms CompressedJump.Scheduler.Work.audit_budget
#print axioms CompressedJump.Scheduler.Work.check_indices
#print axioms CompressedJump.Scheduler.Work.letters_le
#print axioms CompressedJump.Scheduler.Work.trial_product
#print axioms CompressedJump.Scheduler.Work.accounting
#print axioms CompressedJump.Scheduler.Work.measured_spec
#check @CompressedJump.Scheduler.Work.measured_spec
#print axioms CompressedJump.Scheduler.Bulk.rounds_iff
#print axioms CompressedJump.Scheduler.Bulk.repeat_round
#print axioms CompressedJump.Scheduler.Bulk.gap_exact
#print axioms CompressedJump.Scheduler.Bulk.gap_divisor
#print axioms CompressedJump.Scheduler.Bulk.dominant
#print axioms CompressedJump.Scheduler.Bulk.paired_iff
#print axioms CompressedJump.Scheduler.Bulk.leaves_paired
#print axioms CompressedJump.Scheduler.Bulk.to_run
#print axioms CompressedJump.Scheduler.Bulk.tied_prefix
#print axioms CompressedJump.Scheduler.Bulk.paired_prefix
#print axioms CompressedJump.Scheduler.Bulk.tied_end
#print axioms CompressedJump.Scheduler.Bulk.paired_end
#print axioms CompressedJump.Scheduler.Bulk.growth
#print axioms CompressedJump.Scheduler.Bulk.tied_short
#print axioms CompressedJump.Scheduler.Bulk.dominant_short
#check @CompressedJump.spectrum
#check @CompressedJump.Batch.checked_traces
```

</details>

<details>
<summary>Successor Examples.lean and theorem-map example</summary>

```lean
import MathProofs.CompressedJump.Main

open CompressedJump
namespace Trial
inductive T where
  | x | y
  deriving DecidableEq
open T
instance : PartialOrder T where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h
instance : DecidableLE T := fun a b => inferInstanceAs (Decidable (a = b))
instance : DecidableLT T := fun a b =>
  isFalse (fun h => h.2 (Eq.symm (show a = b from h.1)))

def n : Nat := 10^100
def L (a : T) := if a = x then n+2 else n
def u := [x,y]
def h (_ : T) := 0
def tie (b a : T) := decide (a = x ∨ b = y)
def good : Code T := [([x,y],n),([x],2)]
def zeroes : Code T := [([],n),([x],0)] ++ good
def other : Code T := [([y,x],n),([x],2)]
def cut : Cut T := ⟨fun a => decide (a = y),fun _ => none⟩

#guard verify u L (2*n) good
#guard !verify u L (2*n-1) good
#guard verify u L (2*n-1) other
#guard Batch.check u h tie L (2*n) good
#guard Batch.check u h tie L (2*n) zeroes
#guard !Batch.check u h tie L (2*n-1) other
#guard certify u L good cut
#guard !certify u L other cut
#guard !verify u L (2*n) [([x,y],n),([x],1)]
#guard verify u (fun _ => 0) 0 []

open Scheduler
attribute [local instance] Scheduler.labelLT
#guard produce u L == good
#guard scan none (produce u L) == 2*n
#guard verify u L (2*n) (produce u L)
#guard let o := heights u L
       let t := bits u L o
       Batch.check u o (fun a b => t (a,b)) L (2*n) (produce u L)
#guard produce u (fun _ => n) == [([y,x],n)]
#guard produce [y,x] (fun _ => n) == [([x,y],n)]
#guard produce ([] : List Nat) (fun _ => 1) == []
#guard verify [1,2,3] (fun _ => n) 0 (produce [1,2,3] (fun _ => n))
end Trial
namespace PhaseTrial
inductive T where
  | a | b | c | d
  deriving DecidableEq, Repr
open T
def le (x y : T) := x = y ∨ (x = a ∨ x = c) ∧ y = d
instance : PartialOrder T where
  le := le
  le_refl := fun _ => .inl rfl
  le_trans := by
    intro x y z h k
    change le x y at h
    change le y z at k
    unfold le at *
    grind
  le_antisymm := by
    intro x y h k
    change le x y at h
    change le y x at k
    unfold le at *
    grind
instance : DecidableLE T := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ (x = a ∨ x = c) ∧ y = d))
instance : DecidableLT T := fun x y =>
  decidable_of_iff (x ≤ y ∧ ¬y ≤ x) lt_iff_le_not_ge.symm
open Scheduler
def u := [a,b,c,d]
def lengths (n : Nat) (x : T) := if x = a ∨ x = c then 3*n else 2*n
def code (n : Nat) := produce u (lengths n)
attribute [local instance] Scheduler.labelLT
def good (n : Nat) :=
  let h := heights u (lengths n)
  let t := bits u (lengths n) h
  Batch.check u h (fun x y => t (x,y)) (lengths n) (scan none (code n)) (code n)
#guard good 1
#guard good Trial.n
#guard decode (code 1) == [c,a,c,a,c,a,b,d,b,d]
#guard code Trial.n == [([c,a],3*Trial.n),([b,d],2*Trial.n)]
#guard scan none (code Trial.n) == 10*Trial.n - 1
#guard (Work.measured u (lengths Trial.n)).1 == code Trial.n
#guard Bulk.gapLimit Trial.n 3 9 == 3
#guard Bulk.gapLimit Trial.n 1 2 == Trial.n
#guard Bulk.gapLimit Trial.n 1 1 == 0
end PhaseTrial

open CompressedJump CompressedJump.Scheduler

variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
attribute [local instance] Scheduler.labelLT

def generateAndCheck (types : List α) (L : α → Nat) :=
  let h := heights types L
  let t := bits types L h
  let c := produce types L
  let value := scan none c
  (c, value, Batch.check types h (fun x y => t (x,y)) L value c)
```

</details>

### Revised preprint

[`paper.tex`](preprints/compressed-jump-number/paper.tex) and [`paper.pdf`](preprints/compressed-jump-number/paper.pdf) now include the quotient algorithm, unchanged-word proof, complexity boundary, local direct batching proofs and the four-type example. Under the build lock, two runs of `pdftex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex` produced byte-identical files. The final PDF has 14 US Letter pages and 229,585 bytes. `pdfinfo`, `pdftotext -layout` and `pdftoppm` succeeded. I checked the rendered pages and section numbering. There were no box warnings, missing characters or TeX errors.

```text
10f52f2a4146c2d488d50bc0e75b26ad80d97ca23f0d1900ab61262786ac7339  paper.tex
1d5862d6a4702f171f2699cd8fc123bdac17c077ff2fd887209257aba88c43c9  paper.pdf
```

---

## Historical verification at fb5363428

The following is the **prior** math-verify-150 report. Its 26-module scope, gaps, counts, nine-page paper and hashes describe the inherited revision. The successor result above supersedes its discussion of exact generation.

### Revision and scope

- Original draft `03f49ff90629e47b31ec045f4e640b982ed0854b` on `research/compressed-jump-number`. The research directory contains 20 Markdown notes, 15 standalone Lean audits, 29 JavaScript files and one Python file. The original change added no family under `lean/`. The audits address individual identities and certificates. None states or derives the complete compressed algorithm.
- The existing branch commit `092ec22b1b257efeb6fd94c732e6c3155404a1dd` has parents the requested draft and master `26614aa2e35533e467bae91d7a1f137b60ab1ac0`. Commit `e799c22d85401ad21dfe6eb7104fdeb954fc0496` integrated master `f0a66022fe9b7eec848bc0075aabe561c883d7dc` and retained both families in `lean/Mathproofs.lean`. These integrations were on the PR branch.
- Verified Lean source commit `f6477f43bd604f2f075b1a6f3e359ca3fcf070f7`. The scoped sources are the 26 files under `lean/MathProofs/CompressedJump/`, including `Main`. The import list was checked as a diff. The repository-wide umbrella and unrelated families were outside this fresh build. Later documentation, PDF and standalone audit commits preserve the scoped source and toolchain files.
- All Git operations used `git -c core.hooksPath=/dev/null`. The only dossier edits are two Lean compatibility changes described below. Its non-Lean programs were treated as text only. No replay program was run or compiled. No PR merge, change of draft status or PR comment was made.

### Exact claims and proof boundary

For a quotient poset of `q` types, replace each type by a chain of positive binary length, with total length `N`. The [main algorithm note](research/reports/2026-11-29-compressed-jump-number/jump-compressed-greedlex.md) claims the following.

| Draft claim | Verified result and remaining gap |
| --- | --- |
| Compute the maximum and the unchanged expanded GreedLex order as `O(q²)` powers of words of length at most `2q`. Take `O(q³ log(q+1))` comparisons, arithmetic and small-divisor operations on `O(log(N+1))`-bit values, plus `O(q³)` quotient preprocessing. | `spectrum` gives a maximizing code and a witness for every feasible score. Each has at most `(5q+4)q` factors, width at most 2 and exponents at most `N`. `compress` may permute letters. `Priority.exists_sequential`, `Priority.lex_maximum` and `Batch.checked_traces` establish literal optimality, the depth and overlap comparison rule and a four-copy trace check. The construction of a comparison table can use the expansion and allows consistent tie choices for identical signatures. There is no verified efficient table builder, tied or dominant phase generator, event bound or running-time bound. The size theorem does not imply that an accepted greedy trace is short. |
| Check counts, precedence and score on the flat code. Given a quotient extension of score at most `T`, produce a succinct exact witness in polynomial bit time if `T` is at most the maximum. | `verify_iff` proves the Boolean verifier exact. `quotient_target` uses a supplied high code with `F` factors and width `b ≥ 1` and returns at most `F+1+2q` factors of width at most `b`. The proof cuts once, reduces interpolation to at most `2q` letters via `small_bracket` and `small_target`, and uses `fill` to restore deficits. This gives a different proof of existence with a bounded subproblem. The binary-time implementation of cut and sample location, the draft's direct pulls and its cost analysis are unverified. |
| Obtain the support as two endpoints. For nonempty input the alternate maximum is `N − max(1, max_A(h(A) + I(A) − D(A)))`. Here `h` counts nontrivial surviving incomparability components, `I` counts labels of isolated surviving types and `D` counts deleted labels. | `minimum_iff` proves the quotient minimum identity. `interval` proves interpolation even with a fixed predecessor. `spectrum` includes the empty case. `Cut.upper` proves the upper inequality for every valid assignment, `certify_sound` proves sufficiency of equality and `alternating_maximum` attains it for two incomparable chains. Universal tightness of the [cut formula](research/reports/2026-11-29-compressed-jump-number/jump-compressed-endpoints.md), subset optimization and the specialized box and interval algorithms remain unverified. |
| On a supplied normalized width-`t` decomposition of the quotient Hasse graph, return the minimum and a quotient order in deterministic `2^{O(t log(t+1))} q` time, plus decomposition reading costs. | The reduction to the quotient is proved. The [tree decomposition DP](research/reports/2026-11-29-compressed-jump-number/jump-hasse-treewidth-minimum.md), its transitions and complexity are outside the formal proof. The draft makes no polynomial-time claim for the unrestricted quotient minimum. |

The separate counting, hierarchical substitution, indexing, sampling and balance investigations are not consequences of these theorems. No priority claim is made.

### Fresh build

On dominic the pinned compiler reported `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. The nine cached package revisions agreed with `lean/lake-manifest.json`, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The run read only dependency outputs from that cache. A Git archive and an empty, separate output directory on the workshop volume excluded pre-existing project objects. A preliminary isolated `Basic` compile exited 0 and its object was outside the fresh search path.

The following are the effective commands from the worktree root. `S` names the workshop run directory. For a repeat, choose a new empty workshop directory and use the axiom probe below. The build held `flock /tmp/dominic-lean-build.lock`. The free-space guard ran before builds. Minimum measured free space was 122254090240 bytes on root, above the 100 GiB guard.

```bash
set -euo pipefail
git_safe() { command git -c core.hooksPath=/dev/null "$@"; }
exec 9>/tmp/dominic-lean-build.lock
flock 9
space_guard() {
  df -B1 --output=avail / "$S"
  test "$(df -B1 --output=avail / | tail -1)" -gt 107374182400
}
space_guard
P=$(realpath ../math-verify-138-agy/lean/.lake/packages)
D=MathProofs/CompressedJump
mkdir -p "$S/tree" "$S/out/$D"
git_safe archive f6477f43bd604f2f075b1a6f3e359ca3fcf070f7 lean/MathProofs/CompressedJump \
  lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json | tar -xf - -C "$S/tree"
diff -r "$S/tree/lean/$D" "lean/$D"
BASE=$(printf '%s:' "$P"/*/.lake/build/lib/lean)
export TMPDIR="$S" LEAN_NUM_THREADS=2
export LEAN_PATH="$S/out:${BASE%:}"
cd "$S/tree/lean"
for m in Basic Interval Power Runs Pairs Alternate Blocks Priority Sample Target Cut Certified TwoChains Ranks Greedy Signatures Literal Expansion Padding Compression Batch Sequential Trace Depth CheckTrace Main; do
  space_guard
  lean -DwarningAsError=true -o "$S/out/$D/$m.olean" "$D/$m.lean"
done
space_guard
lean -DwarningAsError=true "$S/Axioms.lean"
export LEAN_NUM_THREADS=1
control=0
taskset -c 0 leanchecker MathProofs.CompressedJump.NoSuchModule || control=$?
echo "$control"
space_guard
taskset -c 0 leanchecker --fresh -v MathProofs.CompressedJump.Main
```

The archive comparison and all 26 compiles exited 0. The axiom audit exited 0. The intentional missing-module control exited 1, so an absent target cannot be mistaken for success. The process affinity list for the fresh checker was `0`.

```text
compile Basic   exit=0
compile Interval   exit=0
compile Power   exit=0
compile Runs   exit=0
compile Pairs   exit=0
compile Alternate   exit=0
compile Blocks   exit=0
compile Priority   exit=0
compile Sample   exit=0
compile Target   exit=0
compile Cut   exit=0
compile Certified   exit=0
compile TwoChains   exit=0
compile Ranks   exit=0
compile Greedy   exit=0
compile Signatures   exit=0
compile Literal   exit=0
compile Expansion   exit=0
compile Padding   exit=0
compile Compression   exit=0
compile Batch   exit=0
compile Sequential   exit=0
compile Trace   exit=0
compile Depth   exit=0
compile CheckTrace   exit=0
compile Main   exit=0
axiom audit exit=0
uncaught exception: Could not find any oleans for: MathProofs.CompressedJump.NoSuchModule
negative control exit=1
replaying MathProofs.CompressedJump.Main with --fresh
fresh kernel replay exit=0
```

Additional checks from the repository root used these commands.

```bash
git_safe diff --exit-code 03f49ff90629e47b31ec045f4e640b982ed0854b HEAD -- research/reports/2026-11-29-compressed-jump-number \
  ':(exclude)research/reports/2026-11-29-compressed-jump-number/jump-count-optimal-orders-treewidth-audit.lean' \
  ':(exclude)research/reports/2026-11-29-compressed-jump-number/optimal-chain-stretch-audit.lean'
git_safe diff --exit-code f6477f43bd604f2f075b1a6f3e359ca3fcf070f7 HEAD -- lean/MathProofs/CompressedJump lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
git_safe diff --check origin/master...HEAD -- lean/MathProofs/CompressedJump lean/Mathproofs.lean lean/docs/compressed-jump-number.md preprints/compressed-jump-number CONTENTS.md VERIFY-150.md
grep -nE 'sorry|admit|native_decide|^axiom |^set_option ' lean/MathProofs/CompressedJump/*.lean
```

All three Git checks exited 0. The search exited 1 with zero matches.

### Axiom audit

The probe counts every imported declaration by origin module, including generated declarations. It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The 41 individual axiom reports and the two theorem types below supplement that full sweep.

<details>
<summary>Contents of Axioms.lean</summary>

```lean
import Lean
import MathProofs.CompressedJump.Main

open Lean
#eval show MetaM Unit from do
  let env ← getEnv
  let mut mods : Std.HashSet Name := {}
  let mut checked := 0
  let mut theorems := 0
  let mut used : Std.HashSet Name := {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    unless (`MathProofs.CompressedJump).isPrefixOf m do continue
    mods := mods.insert m
    checked := checked + 1
    if let .thmInfo _ := ci then theorems := theorems + 1
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "unexpected axiom {a} in {n}"
      used := used.insert a
  IO.println s!"{mods.size} modules, {checked} declarations, {theorems} theorems"
  IO.println s!"Axiom union {used.toList.mergeSort (fun a b => a.toString < b.toString)}"
  unless mods.size == 26 do throwError "unexpected module count"
  IO.println "Disallowed axioms 0"

#print axioms CompressedJump.spectrum
#print axioms CompressedJump.bounded_witness
#print axioms CompressedJump.minimum_iff
#print axioms CompressedJump.support_interval
#print axioms CompressedJump.interval
#print axioms CompressedJump.repair
#print axioms CompressedJump.compress
#print axioms CompressedJump.compact_iff
#print axioms CompressedJump.pack_free
#print axioms CompressedJump.Pairs.pair_up
#print axioms CompressedJump.Pairs.reassemble
#print axioms CompressedJump.verify_iff
#print axioms CompressedJump.scan_eq
#print axioms CompressedJump.sample
#print axioms CompressedJump.small_bracket
#print axioms CompressedJump.small_target
#print axioms CompressedJump.target_code
#print axioms CompressedJump.quotient_target
#print axioms CompressedJump.Cut.upper
#print axioms CompressedJump.certify_sound
#print axioms CompressedJump.certified_targets
#print axioms CompressedJump.alternating_maximum
#print axioms CompressedJump.Priority.yank
#print axioms CompressedJump.Priority.greedy_maximum
#print axioms CompressedJump.Priority.exists_ranking
#print axioms CompressedJump.Priority.literal_optimum
#print axioms CompressedJump.expanded_optimum
#print axioms CompressedJump.Priority.lex_maximum
#print axioms CompressedJump.Priority.Sequential.depth_order
#print axioms CompressedJump.Priority.Sequential.overlap
#print axioms CompressedJump.Priority.exists_sequential
#print axioms CompressedJump.Batch.Offsets.cover
#print axioms CompressedJump.Batch.exists_offsets
#print axioms CompressedJump.Batch.same_depth
#print axioms CompressedJump.Batch.test_iff
#print axioms CompressedJump.Batch.tests_iff
#print axioms CompressedJump.Batch.trace_iff
#print axioms CompressedJump.Batch.trace_maximum
#print axioms CompressedJump.Batch.exact_traces
#print axioms CompressedJump.Batch.check_correct
#print axioms CompressedJump.Batch.checked_traces
#check @CompressedJump.spectrum
#check @CompressedJump.Batch.checked_traces
```

</details>

```text
26 modules, 819 declarations, 602 theorems
Axiom union [Classical.choice, Quot.sound, propext]
Disallowed axioms 0
'CompressedJump.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.bounded_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.minimum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.support_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.repair' depends on axioms: [propext]
'CompressedJump.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.compact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.pack_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Pairs.pair_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Pairs.reassemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.verify_iff' depends on axioms: [propext, Quot.sound]
'CompressedJump.scan_eq' depends on axioms: [propext]
'CompressedJump.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.small_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.small_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.target_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.quotient_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Cut.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.certify_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.certified_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.alternating_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Priority.yank' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Priority.greedy_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Priority.exists_ranking' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Priority.literal_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.expanded_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Priority.lex_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Priority.Sequential.depth_order' depends on axioms: [propext, Quot.sound]
'CompressedJump.Priority.Sequential.overlap' depends on axioms: [propext, Quot.sound]
'CompressedJump.Priority.exists_sequential' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Batch.Offsets.cover' depends on axioms: [propext, Quot.sound]
'CompressedJump.Batch.exists_offsets' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Batch.same_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Batch.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Batch.tests_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Batch.trace_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Batch.trace_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Batch.exact_traces' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Batch.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'CompressedJump.Batch.checked_traces' depends on axioms: [propext, Classical.choice, Quot.sound]
@CompressedJump.spectrum : ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : DecidableEq α] [inst_2 : DecidableLE α]
  (types : List α),
  types.Nodup →
    (∀ (a : α), a ∈ types) →
      ∀ (L : α → ℕ),
        (∀ (a : α), 0 < L a) →
          ∃ u d,
            u.Perm types ∧
              CompressedJump.Legal u ∧
                CompressedJump.Witness types.length (CompressedJump.inflate L types).length L
                    (CompressedJump.scan none d) d ∧
                  ∀ (t : ℕ),
                    ((∃ w, CompressedJump.Fits L w ∧ CompressedJump.jumps w = t) ↔
                        CompressedJump.jumps u ≤ t ∧ t ≤ CompressedJump.scan none d) ∧
                      (CompressedJump.jumps u ≤ t →
                        t ≤ CompressedJump.scan none d →
                          ∃ c, CompressedJump.Witness types.length (CompressedJump.inflate L types).length L t c)
@CompressedJump.Batch.checked_traces : ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : DecidableLT α]
  [inst_2 : DecidableLE α] (u : List α) [inst_3 : DecidableEq α] [inst_4 : DecidableLE (CompressedJump.Label α)],
  (∀ (a : α), a ∈ u) →
    ∀ {L : α → ℕ} (w : List α),
      CompressedJump.Fits L w →
        ∃ h tie r sig,
          CompressedJump.Batch.Offsets L h w ∧
            CompressedJump.Priority.Sequential r (CompressedJump.number w) sig ∧
              (∃ c t, CompressedJump.Batch.check u h tie L t c = true) ∧
                (∀ (c : CompressedJump.Code α) (t : ℕ),
                    CompressedJump.Batch.check u h tie L t c = true ↔
                      CompressedJump.Fits L (CompressedJump.decode c) ∧
                        CompressedJump.jumps (CompressedJump.decode c) = t ∧
                          CompressedJump.Priority.Greedy r none (CompressedJump.number (CompressedJump.decode c))) ∧
                  ∀ (c : CompressedJump.Code α) (t : ℕ),
                    CompressedJump.Batch.check u h tie L t c = true →
                      ∀ (v : List α), CompressedJump.Fits L v → CompressedJump.jumps v ≤ t
```

### Executable examples

`lean -DwarningAsError=true "$S/Examples.lean"` exited 0 for the following scratch file. It exercised only the new Lean functions. With two incomparable types of lengths `10^100+2` and `10^100`, both candidate orders are feasible at their own scores. Only the first attains the cut and passes the specified greedy rule. The tests include empty bases, zero powers, a wrong score, a wrong multiplicity and an empty instance.

<details>
<summary>Contents of Examples.lean</summary>

```lean
import MathProofs.CompressedJump.Main

open CompressedJump
namespace Trial
inductive T where
  | x | y
  deriving DecidableEq
open T
instance : PartialOrder T where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h
instance : DecidableLE T := fun a b => inferInstanceAs (Decidable (a = b))
instance : DecidableLT T := fun a b =>
  isFalse (fun h => h.2 (Eq.symm (show a = b from h.1)))

def n : Nat := 10^100
def L (a : T) := if a = x then n+2 else n
def u := [x,y]
def h (_ : T) := 0
def tie (b a : T) := decide (a = x ∨ b = y)
def good : Code T := [([x,y],n),([x],2)]
def zeroes : Code T := [([],n),([x],0)] ++ good
def other : Code T := [([y,x],n),([x],2)]
def cut : Cut T := ⟨fun a => decide (a = y),fun _ => none⟩

#guard verify u L (2*n) good
#guard !verify u L (2*n-1) good
#guard verify u L (2*n-1) other
#guard Batch.check u h tie L (2*n) good
#guard Batch.check u h tie L (2*n) zeroes
#guard !Batch.check u h tie L (2*n-1) other
#guard certify u L good cut
#guard !certify u L other cut
#guard !verify u L (2*n) [([x,y],n),([x],1)]
#guard verify u (fun _ => 0) 0 []

end Trial
```

</details>

### Original supporting audits

The 15 original `*.lean` files were first copied unchanged from the dossier to a separate workshop directory. Each was checked individually with `lean -DwarningAsError=true "$file"` in the same pinned environment. These files are outside the imported family. The counts and axiom sweep above refer only to the new modules.

```text
audit compressed-extension-count-audit.lean exit=0
audit jump-compressed-fixed-profile-audit.lean exit=0
audit jump-compressed-hierarchical-audit.lean exit=0
audit jump-compressed-maximum-fixed-dimension-audit.lean exit=0
audit jump-compressed-modular-minimum-audit.lean exit=0
audit jump-compressed-positive-unrank-audit.lean exit=0
audit jump-count-optimal-orders-treewidth-audit.lean exit=1
audit jump-hasse-treewidth-counting-audit.lean exit=0
audit jump-histogram-incomparability-treewidth-ties-audit.lean exit=0
audit jump-separator-rank-audit.lean exit=0
audit optimal-chain-stretch-audit.lean exit=1
audit poset-chain-balance-audit.lean exit=0
audit poset-chain-balance-index-certificate.lean exit=0
audit poset-chain-wide-gap-certificate.lean exit=0
audit poset-spine-transfer-audit.lean exit=0
```

Two diagnostics became errors under `-DwarningAsError=true`. In `jump-count-optimal-orders-treewidth-audit.lean:49`, `if_neg` was deprecated. The proof now uses `ite_eq_right`. In `optimal-chain-stretch-audit.lean:64`, the hypothesis `hu : 0 ≤ u` was unused. It remains in the theorem under the binder name `_hu`. This changes the name for named argument calls. No assumptions or conclusions changed and no linter was disabled. The scripts and the other 13 Lean files in the dossier are byte-for-byte unchanged.

Commit `bf7c19d6577017d435f623a2900cb9875f9c17ff` contains the fixes. Two attempts to repeat the standalone command-line checks exited 143 while waiting for the shared build lock. Neither started the compiler. For the edited files the final recheck used the pinned Lean language server, with no new object build. The editor client ran `LEAN_NUM_THREADS=1 lean -DwarningAsError=true --server` with the pinned dependency search path, submitted each complete, byte-matched source in a separate untitled buffer and requested `textDocument/waitForDiagnostics`. It rejected errors, warnings or missing axiom reports. Both the server and client exited 0. The leading 3 below denotes information-level diagnostics. These supplementary results are separate from the fresh command-line build and kernel replay of the 26 imported modules.

```text
jump-count-optimal-orders-treewidth-audit.lean 0 errors or warnings, 3 axiom reports
3 'JumpFullOrderAudit.bump_subset_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
3 'JumpFullOrderAudit.signed_covering_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
3 'JumpFullOrderAudit.normalize_one_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
optimal-chain-stretch-audit.lean 0 errors or warnings, 6 axiom reports
3 'OptimalStretch.positiveOffDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
3 'OptimalStretch.endpointTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
3 'OptimalStretch.twoPlaceAtom' depends on axioms: [propext, Classical.choice, Quot.sound]
3 'OptimalStretch.endpointWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
3 'OptimalStretch.widthFourMixture' depends on axioms: [propext, Classical.choice, Quot.sound]
3 'OptimalStretch.exactSmallEnvelopes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Preprint

The committed paper source and PDF are together at `4b133ac85c6d910f30ed882f8a8bb360b7ae3d62`. Plain pdfTeX 1.40.28 (TeX Live 2025/Debian) compiled the source with shell escape disabled. In the workshop render directory the final two passes and the hash comparison all exited 0.

```bash
pdftex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
sha256sum paper.tex paper.pdf > first.sha
pdftex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c first.sha
pdfinfo paper.pdf
pdftotext -layout paper.pdf b.txt
pdftoppm -scale-to 720 -png paper.pdf b
```

The three PDF inspection commands exited 0. The output has 9 US Letter pages, 199,288 bytes. All pages were inspected. The log contained no overfull or underfull boxes, missing characters or TeX errors.

```text
6aff31a852fe844c338d84e21ad40c7a95c3b14e107381a9efecf1e5b6704a1a  paper.tex
b3711936b280f7196720bc35785725f63cfeb240c690240e3134139f6ea31722  paper.pdf
```
