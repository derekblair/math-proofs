# PR #173 verification · Exact fixed-pattern counting

**PASS for the [fixed-pattern theorem](research/prototype-residual-fixed-motifs/PROOF.md).** Under the stated promise on either shore, the verified algorithm returns the exact number of ordinary or induced unlabeled copies. The indexed bit charge is soft-linear for fixed parameters. The clean build, all-declaration axiom check, kernel replay and reproducible PDF passed.

[Draft](https://github.com/derekblair/math-proofs/pull/173) · [Paper](preprints/prototype-motifs/paper.pdf) · [TeX](preprints/prototype-motifs/paper.tex) · [Lean](lean/MathProofs/PrototypeMotifs/Headline.lean) · [Proof map](lean/docs/prototype-motifs.md)

## Statement fidelity

I checked `PrototypeMotifs.Host.exact_count` against the opening theorem of the research statement. The audit below also derives its answer and time conclusions directly from the expanded existential hypothesis. The only inputs of `count` are the host, fixed bounds, fixed pattern and mode. This verification covers the headline. It leaves the separate bounded-expansion logic corollary, comparison claims and other research packets outside the verdict.

| Question | What the Lean development proves |
| --- | --- |
| What is read? | `Host` is a simple bipartite graph with labelled shores and finite neighbor sets. We count the adjacency lists at both endpoints. `volume_eq` gives $2m$ entries. Comparisons first inspect list lengths. The scan bound charges both trials, a capped packing pass, assignment and difference extraction, including the wrong shore. |
| What is hidden? | `Promise` existentially quantifies a shore and designated center per row, with at most $k$ distinct centers and at most $r$ errors each. `Width` bounds the size of bags covering all co-occurring error pairs by $w+1$. Keeping row vertices as isolates is harmless by singleton leaves. The witness may use arbitrary binary sets, so the original opposite-shore sets qualify. |
| Why does recovery work? | Two representatives cannot share a true center on the promised shore. Deleting a fresh difference between nearby centers strictly reduces the number of distinct projections. `Witness.recovered` bounds the common exception by $4r(k-1)+kr$. Attaching row leaves then gives bag size at most $\max(w+1+4r(k-1)+kr,2r+1)$. |
| Does a trial need a decomposition? | No. The proof uses the decomposition to show the degree tests must pass on the promised shore. `trial` gives exactness for *every* passing trial. The algorithm checks forward-list lengths and can accept more graphs than a treewidth recognizer would. |
| What is counted? | A symmetric loopless pattern on $p$ roles may be disconnected or empty. All roles range over the whole host. Pair tests enforce injectivity, all required edges, and all nonedges in induced mode. Every embedding appears once. `orbit_count` proves division by the positive size of the full automorphism group, preserving distinct ordinary edge sets on the same image. |
| What is the complexity claim? | `Certificate.time` bounds `records * bits^4` by $(N+2m+1)(\lfloor\log_2\max(1,N)\rfloor+3)^5$ times an explicit function of $k,r,w,p$. `Certificate.arithmetic` bounds partial products, grouped sums and branch sums throughout the execution. The other fields bound addresses, the divisor and signed word width. |

### Algorithm and model

I used a different proof of the same result. Sorted scans with a length cutoff replace persistent row IDs. A bounded number of peeling stages followed by signed elimination replaces the decomposition algorithm and bag dynamic program. No external treewidth algorithm, logic meta-theorem or conditional running-time lemma occurs as a hypothesis.

The finite functions in Lean describe tables. `pairs` is generated from list squares and `group_bin` identifies the buckets as fibers of one map from host vertices. `recover_key` proves that a leader label and bounded positions reconstruct the entire key. `visits` follows the actual recursive products. Generating all host tuples, repeatedly filtering every row for each bucket or evaluating the specification by brute force would invalidate the accounting. Section 6 gives the deterministic realization by sorted scans, binary tries and elementary integer arithmetic. Lean certifies the indexed record schedule. The implementation of primitive bit operations and the Lean compiler's runtime are outside the formalization.

### Independent finite checks

I wrote separate scratch code for this verification. I enumerated all bipartite adjacency matrices of sizes $0\le a,b\le2$, both choices of trial shore and $(k,r)$ in $\{(1,0),(1,1),(2,0)\}$. I added 60 seeded random matrices with one to four vertices per side. Of 246 trials, 30 exceeded the representative cap and 216 passed. Forty-six rows had negative corrections. For passing trials I compared every recovered adjacency bit with the input and compared the pattern products on all tuples with literal injective enumeration on permutations. I used empty edge sets, paths and disjoint edges on zero through four roles, including coincident test cases at small orders.

| Check | Result |
| --- | ---: |
| Ordinary counts agreeing | 3,240 / 3,240 |
| Induced counts agreeing | 3,240 / 3,240 |
| Full two-role distributive expansions agreeing on the exhaustive hosts | 948 / 948 |
| Products reached after pruning zero unary vectors | 14,080 |

The two-role check used actual grouping on a leader and positions, with a generous width bound and zero unary vectors pruned. These tests supplement the proof. They do not measure the asymptotic bound. No fetched research program was executed, compiled or imported.

## Provenance and conflict resolution

The draft started at `e832fc71051e8572e389326bf7b90ffab15af77c`. Commit `9c65a1407711a62fe7df3d11e03d068db965344b` incorporated master `0ed875e0c1b436de2e45bfc1cbfd3cdf2660da78`. The earlier verification yielded PR head `7ff77613ac404af111a7b625666916c099216477`.

After PRs #149 and #167 landed, I merged master `324d25f28ac9f7a1459ec0a558a6fd69b65c8106` into that PR head. On 15 December 2026 the new clean build and replay used merge commit `97202da3bf22642fb95fee669b1a704e5fcfa73b` with hooks disabled. The final verification update changes only this file.

* Only `lean/Mathproofs.lean` and `CONTENTS.md` overlapped. For each file I checked that both parents' lines occur in order and that the multiplicity of every line equals the sum from the two parents minus the common base. The result retains all four Sheehan imports, `MathProofs.Erdos366.Main`, `MathProofs.PrototypeMotifs` and all three catalogue entries.
* I checked every other path against the contributing parent's Git mode and object ID. Both research diffs are preserved, including all 159 paths added by this PR and the 762 research paths from master.
* I rechecked the statement against the research theorem. The 25 scoped Lean sources, proof map, TeX and PDF are unchanged from the earlier PR head. The proof uses only an existential witness for one shore and covers both counting modes. The fresh audit below checks the statement and both numerical conclusions again.

```bash
set -euo pipefail
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
src=97202da3bf22642fb95fee669b1a704e5fcfa73b
pr=7ff77613ac404af111a7b625666916c099216477
master=324d25f28ac9f7a1459ec0a558a6fd69b65c8106
base=$(git merge-base "$pr" "$master")
test "$(git show -s --format=%P "$src")" = "$pr $master"
git diff --exit-code "$pr" "$src" -- lean/MathProofs/PrototypeMotifs{,.lean} \
  lean/docs/prototype-motifs.md preprints/prototype-motifs research/prototype-residual-fixed-motifs
git diff --exit-code "$src" HEAD -- lean preprints research CONTENTS.md
git diff --exit-code "$master" "$src" -- lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
cmp <(git diff --no-renames --binary "$base" "$pr" -- research) \
    <(git diff --no-renames --binary "$master" "$src" -- research)
cmp <(git diff --no-renames --binary "$base" "$master" -- research) \
    <(git diff --no-renames --binary "$pr" "$src" -- research)
python3 - "$base" "$pr" "$master" "$src" <<'PY'
from collections import Counter
import subprocess, sys
for path in ["lean/Mathproofs.lean", "CONTENTS.md"]:
    base, pr, master, merged = [
        subprocess.check_output(["git", "show", rev + ":" + path]).splitlines()
        for rev in sys.argv[1:]
    ]
    assert Counter(merged) + Counter(base) == Counter(pr) + Counter(master)
    for parent in [pr, master]:
        lines = iter(merged)
        assert all(line in lines for line in parent)
PY
```

## Clean build

The build used an archive of the checked commit and an empty output directory. The only warm inputs were the installed toolchain and pinned external dependencies. The existing project outputs were absent from `LEAN_PATH`. The shared lock covered the fresh Lean build, audit, single-core kernel replay and both PDF builds. I checked free space on the root filesystem before building.

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
plausible dfa4f38190d07c37e315953e08b90fe2d95b3c24
LeanSearchClient d6b4c7be5be75ec4917c873ac50c756dc1436372
importGraph a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93
proofwidgets df72b022e558978a1c50264cfc4d7fec86fa8e04
aesop 4a174c490d8707121c4a9290800489f105d85e07
Qq dce0ad79c486cb1fb504af04f953c3466b0c6db8
batteries 66e469188fe07963e5cf666c7d4433f45b8131c5
Cli c24fe6078c630e89b489bffe59b3e20ac30d12c8
```

Run in Bash from the repository root with `TC` pointing to the pinned toolchain, `PKGS` to the materialized dependencies and `WORK` to a scratch directory on the project volume. The commands below include the machine's disk guard. Across 25 files (2246 lines), the scan found no uses of `sorry`, `admit`, `native_decide` or the other constructs listed below. All 25 compiler invocations exited 0 with warnings treated as errors.

```bash
set -euo pipefail
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
src=97202da3bf22642fb95fee669b1a704e5fcfa73b
export PATH="$TC/bin:$PATH" LEAN_SYSROOT="$TC"
exec 9>/tmp/dominic-lean-build.lock
flock 9
ulimit -s 65536
df -h / .
test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
cert=$(mktemp -d "$WORK/fresh.XXXXXX")
mkdir "$cert/src" "$cert/out"
git archive "$src" lean/MathProofs/PrototypeMotifs{,.lean} lean/Mathproofs.lean \
  lean/lean-toolchain lean/lake-manifest.json lean/lakefile.lean | tar -xf - -C "$cert/src"
export LEAN_PATH="$cert/out:$TC/lib/lean"
for pkg in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible Cli; do
  LEAN_PATH="$LEAN_PATH:$PKGS/$pkg/.lake/build/lib/lean"
done
cd "$cert/src/lean"
lean --version
export PKGS
python3 - <<'PY'
import json,os,subprocess
from pathlib import Path
for p in json.load(open('lake-manifest.json'))['packages']:
    pkg=Path(os.environ['PKGS'])/p['name']
    rev=subprocess.check_output(['git','-C',pkg,'rev-parse','HEAD'],text=True).strip()
    assert rev==p['rev']
    print(p['name'],rev)
PY
scope=(MathProofs/PrototypeMotifs.lean MathProofs/PrototypeMotifs/*.lean)
if grep -nE 'sorry|admit|native_decide|^axiom|^opaque|implemented_by|@\[extern|^unsafe' "${scope[@]}"; then
  exit 3
else
  test "$?" = 1
fi
cat >"$cert/modules" <<'MODULES'
MathProofs.PrototypeMotifs.Layout
MathProofs.PrototypeMotifs.Spread
MathProofs.PrototypeMotifs.Peel
MathProofs.PrototypeMotifs.Gates
MathProofs.PrototypeMotifs.Ports
MathProofs.PrototypeMotifs.Buckets
MathProofs.PrototypeMotifs.Step
MathProofs.PrototypeMotifs.Eliminate
MathProofs.PrototypeMotifs.Index
MathProofs.PrototypeMotifs.Distance
MathProofs.PrototypeMotifs.Recovery
MathProofs.PrototypeMotifs.Scans
MathProofs.PrototypeMotifs.Products
MathProofs.PrototypeMotifs.Leaves
MathProofs.PrototypeMotifs.Promise
MathProofs.PrototypeMotifs.Direction
MathProofs.PrototypeMotifs.Pattern
MathProofs.PrototypeMotifs.Copies
MathProofs.PrototypeMotifs.Counter
MathProofs.PrototypeMotifs.Execution
MathProofs.PrototypeMotifs.Magnitudes
MathProofs.PrototypeMotifs.Arithmetic
MathProofs.PrototypeMotifs.Bits
MathProofs.PrototypeMotifs.Headline
MathProofs.PrototypeMotifs
MODULES
while read -r m; do
  f=${m//.//}
  mkdir -p "$cert/out/$(dirname "$f")"
  df -h / | tail -1
  test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
  nice -n 10 lean -s 65536 -j1 -DwarningAsError=true -R . -o "$cert/out/$f.olean" \
    -i "$cert/out/$f.ilean" "$f.lean"
done <"$cert/modules"
cd "$cert"
```


## Kernel replay and axiom audit

The example checks the raw existential formulation. The audit prints named dependencies, then runs `Lean.collectAxioms` over every declaration originating in the scoped modules, including private and generated declarations. An empty result or any other axiom would fail the audit.

<details>
<summary>Audit.lean</summary>

```lean
import MathProofs.PrototypeMotifs
import Lean

open PrototypeMotifs

example {V : Type} [LinearOrder V] [Fintype V] (G : Host V)
    {k r w p : ℕ} (P : Pattern p) (ind : Bool)
    (h : ∃ b C, ((G.shore b).image C).card ≤ k ∧
      (∀ x ∈ G.shore b, (delta (G.adj x) (C x)).card ≤ r) ∧
      Width (G.errors b C) (w+1)) :
    G.count k r w P ind = copies P G ind ∧
    G.bitWork k r w P ind ≤
      (Fintype.card V + 2*G.edges + 1) * (Nat.log 2 (Fintype.card V)+3)^5 *
        Host.coeff k r w p := by
  obtain ⟨b,C,l,a,t⟩ := h
  have e := G.exact_count (k := k) (r := r) (w := w) ⟨b,C,l,a,t⟩ P ind
  exact ⟨e.answer,e.time⟩

#print axioms exception
#print axioms Host.Witness.recovered
#print axioms Host.Promise.passes
#print axioms recover_key
#print axioms compile_eq
#print axioms run_eq
#print axioms Host.query_val
#print axioms orbit_count
#print axioms Host.correct
#print axioms Host.raw_le
#print axioms plan_le
#print axioms group_bin
#print axioms Host.records_le
#print axioms arithmetic
#print axioms Host.fast
#print axioms Host.exact_count

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let root := `MathProofs.PrototypeMotifs
  let mut names : Array String := #[]
  let mut used : Array Name := #[]
  let mut unexpected := 0
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx]!
    unless root.isPrefixOf mod do continue
    names := names.push n.toString
    for ax in (← Lean.collectAxioms n) do
      unless used.contains ax do used := used.push ax
      unless allowed.contains ax do
        unexpected := unexpected + 1
        IO.println s!"Unexpected dependency {mod} {n} {ax}"
  IO.FS.writeFile "constants.txt" (String.intercalate "\n" (names.qsort (· < ·)).toList ++ "\n")
  IO.println s!"COLLECT_AXIOMS_SUMMARY checked={names.size} non_standard={unexpected} distinct_axioms={used.toList}"
  if names.isEmpty || unexpected != 0 then throwError "Axiom check failed"
```

</details>

Save the block as `$cert/Audit.lean`. Both checker runs were pinned to CPU 0 with `LEAN_NUM_THREADS=1`. The deliberately missing module failed with exit code 1. Replay of the umbrella succeeded with exit code 0, and its verbose log names all 25 family modules.

```bash
nice -n 10 lean -s 65536 -j1 -DwarningAsError=true Audit.lean > axioms.txt
if LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker \
    MathProofs.PrototypeMotifs.NoSuchModule173 >negative.txt 2>&1; then
  exit 5
else
  test "$?" = 1
fi
LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker --verbose \
  MathProofs.PrototypeMotifs 2>&1 | tee replay.txt
test "$(grep -c '^replaying MathProofs.PrototypeMotifs' replay.txt)" = 25
flock -u 9
```

```text
replaying MathProofs.PrototypeMotifs
replaying MathProofs.PrototypeMotifs.Copies
replaying MathProofs.PrototypeMotifs.Buckets
replaying MathProofs.PrototypeMotifs.Headline
replaying MathProofs.PrototypeMotifs.Direction
replaying MathProofs.PrototypeMotifs.Promise
replaying MathProofs.PrototypeMotifs.Recovery
replaying MathProofs.PrototypeMotifs.Peel
replaying MathProofs.PrototypeMotifs.Spread
replaying MathProofs.PrototypeMotifs.Layout
replaying MathProofs.PrototypeMotifs.Magnitudes
replaying MathProofs.PrototypeMotifs.Distance
replaying MathProofs.PrototypeMotifs.Ports
replaying MathProofs.PrototypeMotifs.Leaves
replaying MathProofs.PrototypeMotifs.Scans
replaying MathProofs.PrototypeMotifs.Products
replaying MathProofs.PrototypeMotifs.Gates
replaying MathProofs.PrototypeMotifs.Step
replaying MathProofs.PrototypeMotifs.Arithmetic
replaying MathProofs.PrototypeMotifs.Bits
replaying MathProofs.PrototypeMotifs.Index
replaying MathProofs.PrototypeMotifs.Execution
replaying MathProofs.PrototypeMotifs.Counter
replaying MathProofs.PrototypeMotifs.Eliminate
replaying MathProofs.PrototypeMotifs.Pattern
COLLECT_AXIOMS_SUMMARY checked=783 non_standard=0 distinct_axioms=[propext, Classical.choice, Quot.sound]
```

The audit examined 783 declarations by origin module. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.

<details>
<summary>Named declarations and axiom output</summary>

```text
'PrototypeMotifs.exception' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.Host.Witness.recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.Host.Promise.passes' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.recover_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.compile_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.Host.query_val' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.orbit_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.Host.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.Host.raw_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.plan_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.group_bin' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.Host.records_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.Host.fast' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrototypeMotifs.Host.exact_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## Manuscript

The [reproduction instructions](preprints/prototype-motifs/README.md) specify the environment and flags. Two isolated directories containing only the same TeX source, each typeset twice, produced byte-identical 6-page PDFs. The final logs have no warnings or box diagnostics. Both fresh PDFs matched the committed PDF and the PDF at the previous PR head byte for byte. The source also matched both commits.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/prototype-motifs/paper.tex) | `cab7c3b457c4cfe02a102b1119c3e4dee46c104e3e0399baf9cd058d5aa4ca0a` |
| [paper.pdf](preprints/prototype-motifs/paper.pdf) | `7fff3f28a7dd3ba87fddf1331206a9782b67a1b1448bd73b4ff6d0c3b58d4383` |
