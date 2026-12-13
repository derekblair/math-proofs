# PR #150 verification

**PARTIAL.** The proof gives an unconditional interval theorem with compact witnesses at every attainable score. It also validates an arbitrary proposed GreedLex trace given correct comparison data. Generating the unchanged greedy sequence within the stated size and operation bounds remains unverified.

[Preprint](preprints/compressed-jump-number/paper.pdf) · [TeX](preprints/compressed-jump-number/paper.tex) · [Theorem map](lean/docs/compressed-jump-number.md) · [Lean entry point](lean/MathProofs/CompressedJump/Main.lean) · [Research dossier](research/reports/2026-11-29-compressed-jump-number/)

## Revision and scope

- Original draft `03f49ff90629e47b31ec045f4e640b982ed0854b` on `research/compressed-jump-number`. The research directory contains 20 Markdown notes, 15 standalone Lean audits, 29 JavaScript files and one Python file. The original change added no family under `lean/`. The audits address individual identities and certificates. None states or derives the complete compressed algorithm.
- The existing branch commit `092ec22b1b257efeb6fd94c732e6c3155404a1dd` has parents the requested draft and master `26614aa2e35533e467bae91d7a1f137b60ab1ac0`. Commit `e799c22d85401ad21dfe6eb7104fdeb954fc0496` integrated master `f0a66022fe9b7eec848bc0075aabe561c883d7dc` and retained both families in `lean/Mathproofs.lean`. These integrations were on the PR branch.
- Verified Lean source commit `f6477f43bd604f2f075b1a6f3e359ca3fcf070f7`. The scoped sources are the 26 files under `lean/MathProofs/CompressedJump/`, including `Main`. The import list was checked as a diff. The repository-wide umbrella and unrelated families were outside this fresh build. Later documentation, PDF and standalone audit commits preserve the scoped source and toolchain files.
- All Git operations used `git -c core.hooksPath=/dev/null`. The only dossier edits are two Lean compatibility changes described below. Its non-Lean programs were treated as text only. No replay program was run or compiled. No PR merge, change of draft status or PR comment was made.

## Exact claims and proof boundary

For a quotient poset of `q` types, replace each type by a chain of positive binary length, with total length `N`. The [main algorithm note](research/reports/2026-11-29-compressed-jump-number/jump-compressed-greedlex.md) claims the following.

| Draft claim | Verified result and remaining gap |
| --- | --- |
| Compute the maximum and the unchanged expanded GreedLex order as `O(q²)` powers of words of length at most `2q`. Take `O(q³ log(q+1))` comparisons, arithmetic and small-divisor operations on `O(log(N+1))`-bit values, plus `O(q³)` quotient preprocessing. | `spectrum` gives a maximizing code and a witness for every feasible score. Each has at most `(5q+4)q` factors, width at most 2 and exponents at most `N`. `compress` may permute letters. `Priority.exists_sequential`, `Priority.lex_maximum` and `Batch.checked_traces` establish literal optimality, the depth and overlap comparison rule and a four-copy trace check. The construction of a comparison table can use the expansion and allows consistent tie choices for identical signatures. There is no verified efficient table builder, tied or dominant phase generator, event bound or running-time bound. The size theorem does not imply that an accepted greedy trace is short. |
| Check counts, precedence and score on the flat code. Given a quotient extension of score at most `T`, produce a succinct exact witness in polynomial bit time if `T` is at most the maximum. | `verify_iff` proves the Boolean verifier exact. `quotient_target` uses a supplied high code with `F` factors and width `b ≥ 1` and returns at most `F+1+2q` factors of width at most `b`. The proof cuts once, reduces interpolation to at most `2q` letters via `small_bracket` and `small_target`, and uses `fill` to restore deficits. This gives a different proof of existence with a bounded subproblem. The binary-time implementation of cut and sample location, the draft's direct pulls and its cost analysis are unverified. |
| Obtain the support as two endpoints. For nonempty input the alternate maximum is `N − max(1, max_A(h(A) + I(A) − D(A)))`. Here `h` counts nontrivial surviving incomparability components, `I` counts labels of isolated surviving types and `D` counts deleted labels. | `minimum_iff` proves the quotient minimum identity. `interval` proves interpolation even with a fixed predecessor. `spectrum` includes the empty case. `Cut.upper` proves the upper inequality for every valid assignment, `certify_sound` proves sufficiency of equality and `alternating_maximum` attains it for two incomparable chains. Universal tightness of the [cut formula](research/reports/2026-11-29-compressed-jump-number/jump-compressed-endpoints.md), subset optimization and the specialized box and interval algorithms remain unverified. |
| On a supplied normalized width-`t` decomposition of the quotient Hasse graph, return the minimum and a quotient order in deterministic `2^{O(t log(t+1))} q` time, plus decomposition reading costs. | The reduction to the quotient is proved. The [tree decomposition DP](research/reports/2026-11-29-compressed-jump-number/jump-hasse-treewidth-minimum.md), its transitions and complexity are outside the formal proof. The draft makes no polynomial-time claim for the unrestricted quotient minimum. |

The separate counting, hierarchical substitution, indexing, sampling and balance investigations are not consequences of these theorems. No priority claim is made.

## Fresh build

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

## Axiom audit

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

## Executable examples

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

## Original supporting audits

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

## Preprint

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
