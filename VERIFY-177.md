# PR #177 · Sharp strong cliques in C₆-free graphs

**PASS.** For every integer Δ ≥ 5, the largest possible strong clique in a finite simple graph of maximum degree at most Δ with no six-cycle has **5Δ − 10 edges**. `C6Sharp.sharp` proves both the upper bound and attainment with no additional hypotheses. The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

| Check | Result |
|---|---|
| Fresh compilation and kernel replay | 14 of 14 modules passed both checks |
| Axiom audit | 2,006 declarations, 3 standard axioms, 0 others |
| Source scan | 19 Lean files, 0 forbidden tokens |
| Paper | 6 pages, 2 byte-identical builds |

## Statement and scope

[Paper](preprints/c6-sharp/paper.pdf) · [Source](preprints/c6-sharp/paper.tex) · [Proof map](lean/docs/c6-sharp.md) · [Dossier](research/dossiers/c6-strong-clique/README.md) · [Audit](lean/C6SharpAudit.lean)

The [public interface](lean/MathProofs/C6Sharp/Main.lean) matches Theorem 1 and the dossier. The [audit](lean/C6SharpAudit.lean) checks this application against the fully expanded problem, spelling out the set and adjacency predicate independently of `sizes` and `Strong`.

```lean
example (Δ : ℕ) (lo : 5 ≤ Δ) :
    IsGreatest (C6Sharp.sizes Δ) (5 * Δ - 10) :=
  C6Sharp.sharp Δ lo
```

| Part of the claim | What the proof checks |
|---|---|
| Host and selected edges | `sizes Δ` ranges over finite vertex types of arbitrary order. Every ambient degree is at most Δ. The selected set `F` consists of unordered pairs in the simple graph's edge set. The finite enumeration and decision procedures impose no extra graph hypothesis. |
| Strong adjacency | `Strong G F` permits the four endpoint equalities and all four cross adjacencies in the **ambient** graph. A joining edge may be unselected. |
| Cycle exclusion | A closed walk with `IsCycle` and length six is forbidden. There is no inducedness condition. |
| Upper bound | `C6Sharp.upper` makes the spanning graph with edge set exactly `F` and applies [`C6Skeleton.strong_clique_c6_upper`](lean/MathProofs/C6Sharp/Upper.lean). The proof chooses a maximum matching itself. It supplies the chart and counting certificates internally. |
| Attainment | [`C6Skeleton.strong_clique_c6_attains`](lean/MathProofs/C6Sharp/Witness.lean) selects all edges of a five-vertex clique with Δ − 4 private leaves per vertex. The degree bound, absence of a six-cycle and strong adjacency are proved. The lower count of 10 + 5(Δ − 4) together with the upper bound gives equality. |

Thus the proposed maximum belongs to the set and bounds every member. The theorem makes no claim about the exact optima below five. In particular, the [cap-four counterexample](preprints/even-cycle-strong-clique/) has eleven selected edges.

## Cross-check of the paper

An independent calculation from the pseudocode reproduced the tables in §§3–5. Each extension was tested for simple paths, then graphs were identified under permutations of pairs and endpoint swaps. The counts of surviving extensions for one through six pairs were 1, 4, 14, 28, 2, 0. The respective numbers of classes were 1, 1, 3, 4, 1, 0. Adding all legal missing edges produced the same classes as the two lists in [Charts](lean/MathProofs/C6Sharp/Charts.lean).

| Pairs | Charts | Caps | Direct bounds | Remaining cases |
|---:|---:|---|---:|---|
| 3 | 30 | 5–7 | 88 of 90 | Chart 29 at 5 and 6 |
| 4 | 15 | 5–19 | 220 of 225 | Charts 0, 1, 2, 4 and 6 at 5 |

The only deficient contact set for chart 29 is $\{0,3,5\}$ with deficit one. Two copies create a six-cycle. Charging it once gives 15 and 19 against targets 15 and 20. In the five four-pair cases the respective numbers of compatible subfamilies were 96, 168, 24, 24 and 27, of which 8, 12, 2, 2 and 8 were maximal. The largest paired bound was 14 in each case. These counts check the exposition. Lean proves the exceptional inequalities by [splitting and charging](lean/MathProofs/C6Sharp/Exceptions.lean) without assuming the counts or any external computation.

## Inputs and integrity

The current verification covers merge `3eed6c1eafa074e2867727260d9f93ca007d9ada` of master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through #180 into the previous PASS head `4d809fd6f3c223246c9c2c5b06bc7b8be5717182`. The two conflicts were in [CONTENTS.md](CONTENTS.md) and [lean/Mathproofs.lean](lean/Mathproofs.lean). Both files retain the original entries for #177, #178 and #180 exactly once, in that order. Removing the #177 insertion reproduces master byte for byte. Removing the #178 and #180 insertions reproduces the previous PR head.

The merge left the C6Sharp modules, audit, proof map, pins, dossier and preprint directory byte-identical to the previous PASS head. The six-page PDF was retained after a new `qpdf --check` and byte comparisons against both original builds.

The first verification used merge `2c43a88d588bc83266e772b8ef331d578ede7654`. At preflight, master was `795e6ef3f1c3a2d6c3ae54bd4f6842a7d787f6c1` through #174. Master advanced during verification. Merge `bbc249b8c850171f2efecf3d3f008b043e0104e6` incorporates #175 at `c6deddc7dcd84b5b1845a59a65c07b5e27277985`. The [umbrella import](lean/Mathproofs.lean) retains `MathProofs.PooledExposure`, `MathProofs.CHLocal.Main` and `MathProofs.C6Sharp`. The 14 C6Sharp modules, manuscript source and three pin files compare byte for byte with `bf25c3ff2d67d34f24abfebc13f0d2d08fd61d80`. The merged sources were also compared directly to the build directory. The only additional Lean file is the standalone audit.

| Input | Identifier |
|---|---|
| Lean via elan | `4.35.0` · `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `lean/lake-manifest.json` SHA-256 | `9957e236de957d7118a8a018622500ae3d787ddf94ef90691c0cb79baa843350` |
| `lean/MathProofs/C6Sharp/` Git tree | `331744023e315f1b6808ca2a084b2b5544ae209a` |
| `lean/MathProofs/C6Sharp.lean` Git blob | `69c818053d558b15741dc35c6e761c863b11d45b` |

All nine read-only dependency checkouts matched the manifest with clean tracked files. The scan of all 19 changed Lean files, including the audit, umbrella and three research sources, found zero occurrences of `sorry`, `admit` or `native_decide` as words, including in comments. The only substring match was the identifier `graph_admitted_pair_stocks` in the historical dossier.

The [research dossier](research/dossiers/c6-strong-clique/) is unchanged since `cde0700bb`, and all 11 entries of its checksum file matched. The original standalone proof and stored logs were treated as data. The dossier retains two lines of trailing whitespace in the historical Lean files and one extra blank line at the end of `exact_c6.py`. A scoped whitespace check passes for the Lean library, preprint, catalog and verification record.

## Fresh build and kernel replay

Each run started with an empty output tree on bakkie. Only external dependencies were prebuilt. The source archive was compiled in import order with `--trust=0` and warnings as errors. The builds began at 14:02:20 UTC and 14:59:16 UTC on 15 December 2026. The second build used a fresh Git archive of the merge through #180. Each step held the shared `/tmp/math-lean-build.lock` and the worktree group's `lean-build.lock` after a space check. All recorded free-space checks exceeded 1.6 TB against the 100 GiB floor.

| Module | Declarations | First build (s) | After #180 (s) |
|---|---:|---:|---:|
| `MathProofs.C6Sharp.Scaffolds` | 318 | 3.37 | 3.28 |
| `MathProofs.C6Sharp.Core` | 26 | 1.74 | 1.70 |
| `MathProofs.C6Sharp.Matching` | 32 | 0.94 | 0.92 |
| `MathProofs.C6Sharp.Incidence` | 18 | 0.84 | 0.82 |
| `MathProofs.C6Sharp.Charts` | 165 | 4.43 | 4.32 |
| `MathProofs.C6Sharp.Contacts` | 87 | 1.15 | 1.12 |
| `MathProofs.C6Sharp.Stocks` | 30 | 0.97 | 0.98 |
| `MathProofs.C6Sharp.Charging` | 13 | 0.91 | 0.89 |
| `MathProofs.C6Sharp.Regular` | 756 | 181.19 | 178.32 |
| `MathProofs.C6Sharp.Exceptions` | 340 | 9.48 | 9.45 |
| `MathProofs.C6Sharp.Upper` | 166 | 204.71 | 206.34 |
| `MathProofs.C6Sharp.Witness` | 51 | 0.93 | 0.94 |
| `MathProofs.C6Sharp.Main` | 4 | 0.76 | 0.75 |
| `MathProofs.C6Sharp` | 0 | 0.63 | 0.62 |

All 14 compilations exited 0 in each run. After #180, the audit exited 0 in 0.78 s with byte-identical output, including the 14 named axiom checks below. The full kernel replay with one Lean thread on CPU 15 exited 0 in 447.67 s. Its 14 module names matched the build list exactly. The negative control `MathProofs.C6Sharp.DoesNotExist` exited 1 with the expected missing-module diagnostic.

In the first verification, an initial replay process ended with exit 143 before it returned a verdict. A complete rerun of `leanchecker -v MathProofs.C6Sharp` with one Lean thread on CPU 15 exited 0 in 447.94 s. Its sorted module list exactly matched the 14 sources and build targets. The replay covers the project family against its pinned imports.

## Axiom audit

The audit enumerates declarations by their defining module, including private and generated constants. It calls `Lean.collectAxioms` on each declaration and fails on any dependency outside the three-name allowlist. All 14 named `#print axioms` queries independently report the same three names. The aggregate module only imports `Main`, so it contributes zero declarations.

The audit counted **2,006 declarations** (1,608 theorems and 398 others), **3 distinct standard axioms** and **0 nonstandard axioms**. The standalone audit file itself is outside the family count. An initial version of the audit failed type inference for its counters. Declaring the counters as `Nat` fixed the audit without changing the proof.

<details>
<summary>Exact Lean output, including module counts</summary>

```text
C6Sharp.sharp (Δ : ℕ) (lo : 5 ≤ Δ) : IsGreatest (C6Sharp.sizes Δ) (5 * Δ - 10)
C6Sharp.upper {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (lo : 5 ≤ Δ)
  (cap : ∀ (v : V), G.degree v ≤ Δ) (free : ¬∃ x p, p.IsCycle ∧ p.length = 6) {F : Finset (Sym2 V)}
  (sub : F ⊆ G.edgeFinset) (strong : C6Sharp.Strong G F) : F.card ≤ 5 * Δ - 10
'C6Sharp.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6Sharp.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6Skeleton.strong_clique_c6_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6Skeleton.strong_clique_c6_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6MaxMatching.edge_count_of_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6Skeleton.no_six_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6Skeleton.card_edges_le_of_matching_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6Skeleton.normalized_support3' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6Skeleton.normalized_support4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6Skeleton.count_matching3' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6Skeleton.count_matching4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6HairyFiveWitness.c6_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6HairyFiveWitness.strong' depends on axioms: [propext, Classical.choice, Quot.sound]
'C6HairyFiveWitness.attains_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.C6Sharp.Scaffolds 318
MathProofs.C6Sharp.Charts 165
MathProofs.C6Sharp.Incidence 18
MathProofs.C6Sharp.Contacts 87
MathProofs.C6Sharp.Matching 32
MathProofs.C6Sharp.Stocks 30
MathProofs.C6Sharp.Regular 756
MathProofs.C6Sharp.Charging 13
MathProofs.C6Sharp.Exceptions 340
MathProofs.C6Sharp.Core 26
MathProofs.C6Sharp.Upper 166
MathProofs.C6Sharp.Witness 51
MathProofs.C6Sharp.Main 4
MathProofs.C6Sharp 0
MODULES=14 DECLARATIONS=2006 THEOREMS=1608
AXIOMS=3 NONSTANDARD=0
```

</details>

## Paper

Two clean directories each received the identical [manuscript](preprints/c6-sharp/paper.tex) and the [driver shown in the README](preprints/c6-sharp/README.md#reproduction). Tectonic 0.17.0 ran offline with cached bundle v33, untrusted mode and `SOURCE_DATE_EPOCH=1797292800`. The driver sends the pdfTeX vector commands to xdvipdfmx and uses upright running heads. Two preliminary runs had stopped on uncached slanted and small-cap fonts. No package was installed or manuscript text changed.

Both final builds exited 0. The two outputs and the [committed six-page PDF](preprints/c6-sharp/paper.pdf) compare byte for byte (66,402 bytes). Both passed `qpdf --check`. The engine printed host Fontconfig warnings. All 16 fonts are embedded, and neither final TeX log reports missing characters, undefined references or overfull or underfull boxes. All six pages were rendered and inspected, including the drawing of the five-vertex core, the chart tables and the pseudocode.

| File | SHA-256 |
|---|---|
| `paper.tex` | `27bebb7ff13bd75931c393fc9ed04d36715e3ff6dfa8dee5d41a6551a4e3fa99` |
| `paper.pdf` | `a162e9a4dd9e626bd633e087e2669d51b336c27beb52b590c2e2484cf0abd230` |

## Reproduce the Lean checks

Run the following from the repository root in Bash. Set `S` to the absolute path of a new, empty directory on the workshop volume and `PKG` to the read-only directory of pinned Lake packages. The lock files on the verification host are shared across worktrees. The build uses the project pin through elan and never runs a dossier program or Git hook.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
git_no_hooks() { git -c core.hooksPath=/dev/null -c core.fsmonitor=false "$@"; }
guard_disk() {
  test "$(df -B1 --output=avail "$S" | tail -1)" -ge 107374182400
}
guard_disk
base=4b9a3b5729364d9f8a7c16898f38ac9593d2bb33
prior=4d809fd6f3c223246c9c2c5b06bc7b8be5717182
git_no_hooks merge-base --is-ancestor "$prior" HEAD
git_no_hooks diff --quiet "$prior" HEAD -- lean/MathProofs/C6Sharp{,.lean} \
  lean/{lean-toolchain,lakefile.lean,lake-manifest.json,C6SharpAudit.lean} \
  lean/docs/c6-sharp.md research/dossiers/c6-strong-clique preprints/c6-sharp
git_no_hooks merge-base --is-ancestor "$base" HEAD
git_no_hooks diff --quiet bf25c3ff2 HEAD -- lean/MathProofs/C6Sharp{,.lean} \
  lean/{lean-toolchain,lakefile.lean,lake-manifest.json} \
  research/dossiers/c6-strong-clique preprints/c6-sharp/paper.tex
mapfile -t files < <(git_no_hooks diff --name-only "$base" HEAD -- '*.lean')
test "${#files[@]}" -eq 19
if git_no_hooks grep -nEw 'sorry|admit|native_decide' HEAD -- "${files[@]}"; then
  exit 1
else
  test $? -eq 1
fi
mkdir "$S/tree" "$S/temp"
git_no_hooks archive HEAD lean/MathProofs/C6Sharp{,.lean} lean/C6SharpAudit.lean \
  lean/{lean-toolchain,lakefile.lean,lake-manifest.json} preprints/c6-sharp/paper.tex |
  tar -x -C "$S/tree"
exec 8< "$(git_no_hooks rev-parse --git-common-dir)/lean-build.lock"
exec 9< /tmp/math-lean-build.lock
flock -x 8
flock -x 9
cd "$S/tree/lean"
export TMPDIR="$S/temp" LEAN_NUM_THREADS=4
out="$PWD/.lake/build/lib/lean"
mkdir -p "$out/MathProofs/C6Sharp"
ln -s "$PKG" .lake/packages
lean --version
python3 - <<'PY'
import json, subprocess
for dep in json.load(open('lake-manifest.json'))['packages']:
    cmd = ['git', '--no-optional-locks', '-c', 'core.hooksPath=/dev/null',
           '-c', 'core.fsmonitor=false', '-C', '.lake/packages/' + dep['name']]
    assert subprocess.check_output(cmd + ['rev-parse','HEAD'], text=True).strip() == dep['rev']
    subprocess.run(cmd + ['diff','--quiet','HEAD'], check=True)
PY
export LEAN_PATH="$out"
for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
modules=()
for part in Scaffolds Core Matching Incidence Charts Contacts Stocks Charging \
            Regular Exceptions Upper Witness Main; do
  modules+=("MathProofs.C6Sharp.$part")
done
modules+=(MathProofs.C6Sharp)
printf '%s\n' "${modules[@]}" | sort > "$S/expected"
find MathProofs -name '*.lean' | sed -e 's/\.lean$//' -e 's,/,.,g' | sort | diff "$S/expected" -
compile=(lean --trust=0 -DwarningAsError=true)
for m in "${modules[@]}"; do
  guard_disk
  path=${m//.//}
  "${compile[@]}" -R . -o "$out/$path.olean" "$path.lean"
done
guard_disk
"${compile[@]}" C6SharpAudit.lean | tee "$S/audit.log"
grep -Fx 'MODULES=14 DECLARATIONS=2006 THEOREMS=1608' "$S/audit.log"
grep -Fx 'AXIOMS=3 NONSTANDARD=0' "$S/audit.log"
export LEAN_NUM_THREADS=1
guard_disk
if leanchecker -v MathProofs.C6Sharp.DoesNotExist > "$S/missing.log" 2>&1; then
  exit 1
else
  test $? -eq 1
fi
grep -F 'Could not find any oleans for: MathProofs.C6Sharp.DoesNotExist' "$S/missing.log"
guard_disk
taskset -c 15 nice -n 10 stdbuf -oL -eL leanchecker -v MathProofs.C6Sharp 2>&1 | tee "$S/replay.log"
awk '/^replaying / {print $2}' "$S/replay.log" | sort | diff -u "$S/expected" -
exec 9<&- 8<&-
```
