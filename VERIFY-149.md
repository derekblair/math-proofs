# PR #149 verification

**PASS** for the six-cut dichotomy, the eight-cut support and complement theorem, and the support-free eight-cut theorem through shore order five. **PARTIAL** for the broader dossier, including its support-free result through shore order twelve. This receipt concerns [the research branch](https://github.com/derekblair/math-proofs/pull/149). The PR remains a draft.

The fresh Lean 4.35.0 build and kernel replay passed for all 34 library modules. The axiom audit covered 6,527 declarations and found only `propext`, `Classical.choice` and `Quot.sound`. The nine-page PDF matches the source.

## Part I · Baseline

At `7d980fd74aae04cb8e1c950d53a238c3ea9e2a91` the two library files checked a nine-vertex guard calculation and a 22-vertex fixture's two matching enumerations and alternate ordering. These finite computations did not imply the cut theorems. The [first receipt](https://github.com/derekblair/math-proofs/blob/a80c41b928b9970785e570aa7906f5e7cbe7efce/VERIFY-149.md) recorded the twelve-module intermediate result. The six-cut theorem was complete but the eight-cut support argument still required `IsEmpty EightCutParityModel`.

On resuming at `c19476dde5ed125459a53b6d12c7310264ba951b`, I found the 13 refutations and their application to the support theorem already on the branch. I checked the graph statements and the certificate reduction, extended the proofs and rebuilt the entire scope. The figures below refer to that fresh run.

## Part II · What the graph theorems prove

Let `R` be a Hamilton cycle of a finite simple 4-regular graph. Suppose the remaining edges form two blue cycles spanning complementary vertex sets `X` and `Xᶜ`. Count cut edges by label, permitting coincident endpoints. Cycles are undirected edge sets.

* [Six edges](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.sixCut_twoCycle_headline` gives another all-six Hamilton cycle or at least nine distinct two-element subsets of the cut, each the exact crossing set of a Hamilton cycle. Either alternative implies a second cycle.
* [Eight edges with a support condition](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.eightCut_support_headline` gives a second Hamilton cycle using two, four or eight cut edges when either singleton support graph or either complement lacks a perfect matching. A singleton support edge requires a spanning path and a complementary three-path cover on the remaining labels. The complement uses the 28 unordered pairs of distinct labels.
* [Eight edges with a short shore](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.eightCut_short_shore_headline` gives the same conclusion if either shore has at most five vertices, without a matching condition or a bound on the other shore. The [short-shore argument](lean/MathProofs/Sheehan/EightCutShort.lean) constructs the required covers directly on the square and pentagon.
* [Obstructions](lean/MathProofs/Sheehan/WeakConnectivity.lean) — for each positive `k`, a single four-vertex-connected simple quartic graph on `40k` vertices has a family of `7^k` distinct Hamilton cycles failing the weak blue-domination criterion. [Packing](lean/MathProofs/Sheehan/QuarticPacking.lean) bounds the largest distance-three packing in any simple quartic skeleton of order `m` between `⌈m/17⌉` and `⌊m/5⌋`. The [22-vertex graph](lean/Mathproofs/Combinatorics/SheehanFixtureConnectivity.lean) is also quartic and four-vertex-connected, by four internally disjoint routes from each of four roots.

These statements correspond to the dossier's [six-cut dichotomy](research/reports/2026-11-29-sheehan-three-cut/sheehan-six-red-cut-two-blue.md), [eight-cut support theorem](research/reports/2026-11-29-sheehan-three-cut/sheehan-eight-support.md) and [exponential obstruction family](research/reports/2026-11-29-sheehan-three-cut/MANY-HAMILTON-WEAK-OBSTRUCTIONS.md). The [proof map](lean/docs/sheehan-hamilton-switching-cuts.md) also covers the Berman and Thomason parity theorems, four-cut switching with its precise mark restrictions, the alternating-rectangle criterion and the odd-shore family.

### How the certificate premise was discharged

[EightCutParity](lean/MathProofs/Sheehan/EightCutParity.lean) constructs the parity data under the assumption that no other Hamilton cycle uses two, four or eight cut edges. The proof imposes no condition on six-crossing cycles. The missing-matching restriction on one shore is added only for the support theorem. [ModelReduction](lean/MathProofs/Sheehan/EightCutCert/ModelReduction.lean) identifies all 105 matchings, proves the eight-bit profile identities and reduces the odd pairing to 13 representatives. Its `origClause_sound` proves the original clauses on 448 Boolean variables from the model. The [kernel checker](lean/MathProofs/Sheehan/EightCutCert/RupKernel.lean) proves soundness of reverse unit propagation. Across `Orbit00` through `Orbit12`, the proof checks 7,679 initial clauses and 2,741 derived clauses, ending in an empty clause for each representative. Thus [`Sheehan.EightCutParity.eightCutParityModel_isEmpty`](lean/MathProofs/Sheehan/EightCutCert/Unsat.lean) supplies the premise of `eightCut_support_second_hamilton_of_unsat`. The exported graph theorem takes no SAT or certificate-validity premise. The dossier's separate 737,806-step external refutation is unnecessary.

### Remaining scope

The [short-side note](research/reports/2026-11-29-sheehan-three-cut/sheehan-eight-short-side.md) reports 4,521,361 forest orbits for orders four through twelve. This proof handles the first two orders directly. It does not certify the remaining 4,521,359 cases at orders six through twelve or imply a thirteen-vertex lower bound. The unrestricted eight-cut case and Sheehan's conjecture remain open.

For the [locked-matching fixture](research/reports/2026-11-29-sheehan-three-cut/BOTH-FIXED-MATCHINGS-LOCKED.md), Lean verifies that each phase of the enumeration returns 22 entries and one passes the connectivity test. It also checks an alternate cyclic ordering, regularity and vertex connectivity. The formalization does not yet prove that the enumeration represents every Hamilton cycle retaining the matching, that every minimum edge cut isolates a vertex or that the graph has exactly 5,051 Hamilton cycles.

Further claims outside this audit include the lift for arbitrary quartic skeletons, the remaining four-cut census and nonaligned cases, multi-component extensions and exploratory notes. The standalone research files are outside the library build.

## Reproduction and observed results

The libraries and paper were checked at `7276cd1bc6d643243787e00171f88d59bac5c628`. The first run of the standalone audit exited 1 after the 30 individual axiom reports. Lean inferred `MessageData` for the module counter. Commit `543ba132c16d6fb0c6ef99eb866ffb3fec56c09e` annotated both counters as `Nat` and changed only `lean/SheehanAudit.lean`. The corrected audit ran against the same fresh library outputs. The commands below use that corrected source commit throughout.

The [paper](preprints/sheehan-hamilton-switching-cuts/paper.pdf) and [Lean files](lean/MathProofs/Sheehan/) can be compared against this commit independently of this receipt. The standard repository pin is `leanprover/lean4:v4.35.0`. The nine existing dependency checkouts matched all nine revisions in `lean/lake-manifest.json` and had no tracked modifications. I reused their compiled libraries and the installed toolchain. No previous project output directory was on the verification search path.

```text
mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
plausible dfa4f38190d07c37e315953e08b90fe2d95b3c24
LeanSearchClient d6b4c7be5be75ec4917c873ac50c756dc1436372
importGraph a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93
proofwidgets df72b022e558978a1c50264cfc4d7fec86fa8e04
aesop 4a174c490d8707121c4a9290800489f105d85e07
Qq dce0ad79c486cb1fb504af04f953c3466b0c6db8
batteries 66e469188fe07963e5cf666c7d4433f45b8131c5
Cli c24fe6078c630e89b489bffe59b3e20ac30d12c8
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

I used `git -c core.hooksPath=/dev/null` for Git operations on `dominic`. I treated the dossier scripts and executables only as data. No Git hooks ran. The working files and build outputs stayed on the workshop volume. The process acquired `/tmp/dominic-lean-build.lock`, ran one compilation at a time and checked `df -h / "$S"` and the 100 GiB free-space floor before each build. Root had 114 GiB free at the start of the fresh build.

During setup I invoked `leanchecker --help` without pinning it. It started work instead of printing help. I pinned and stopped that process and discarded the probe. The missing-module test and full verification replay both started pinned to CPU 15.

The following Bash commands reproduce the scope. Set `S` to an empty directory on that volume, `PKG` to the existing pinned Lake packages directory and `LEAN_SYSROOT` to the pinned Lean installation.

```bash
set -euo pipefail
exec 9>/tmp/dominic-lean-build.lock
flock 9
git_no_hooks() { git -c core.hooksPath=/dev/null "$@"; }
guard_disk() {
  df -h / "$S"
  test "$(df -B1 --output=avail / | tail -1)" -ge 107374182400
}
mkdir "$S/tree" "$S/lib" "$S/tmp"
export TMPDIR="$S/tmp"
test "$(git_no_hooks diff --name-only 7276cd1bc6d643243787e00171f88d59bac5c628 543ba132c16d6fb0c6ef99eb866ffb3fec56c09e)" = lean/SheehanAudit.lean
git_no_hooks archive 543ba132c16d6fb0c6ef99eb866ffb3fec56c09e lean | tar -x -C "$S/tree"
src="$S/tree/lean"
bin="$LEAN_SYSROOT/bin"
"$bin/lean" --version
python3 - "$src/lake-manifest.json" "$PKG" <<'PY'
import json, pathlib, subprocess, sys
for p in json.load(open(sys.argv[1]))['packages']:
    dep = pathlib.Path(sys.argv[2]) / p['name']
    cmd = ['git', '-c', 'core.hooksPath=/dev/null', '-C', str(dep)]
    assert subprocess.check_output(cmd + ['rev-parse', 'HEAD'], text=True).strip() == p['rev']
    subprocess.run(cmd + ['diff', '--quiet', 'HEAD'], check=True)
PY
export LEAN_PATH="$S/lib:$LEAN_SYSROOT/lib/lean"
for d in "$PKG"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
mapfile -t modules < <(awk '/^import / { print $2 }' "$src/MathProofs/Sheehan.lean")
modules+=(MathProofs.Sheehan Mathproofs.Combinatorics.SheehanOddGuardModule
          Mathproofs.Combinatorics.SheehanBothFixedMatchings
          Mathproofs.Combinatorics.SheehanFixtureConnectivity)
for m in "${modules[@]}"; do
  guard_disk
  file="${m//.//}"
  mkdir -p "$(dirname "$S/lib/$file.olean")"
  "$bin/lean" --trust=0 -DwarningAsError=true -R "$src" \
    -o "$S/lib/$file.olean" "$src/$file.lean"
done
export LEAN_NUM_THREADS=1
check=(taskset -c 15 nice -n 10 "$bin/leanchecker" -v)
guard_disk
if "${check[@]}" MathProofs.Sheehan.DoesNotExist > "$S/missing.log" 2>&1; then
  exit 1
else
  test "$?" -eq 1
fi
grep -F 'Could not find any oleans for: MathProofs.Sheehan.DoesNotExist' "$S/missing.log"
guard_disk
"${check[@]}" MathProofs.Sheehan Mathproofs.Combinatorics 2>&1 | tee "$S/replay.log"
printf '%s\n' "${modules[@]}" | sort > "$S/expected"
awk '/^replaying / { print $2 }' "$S/replay.log" | sort > "$S/actual"
diff -u "$S/expected" "$S/actual"
guard_disk
"$bin/lean" --trust=0 -DwarningAsError=true "$src/SheehanAudit.lean"
```

The archive, extraction, pin check, and version check each exited 0. Each of the 34 library modules below was built from source, covering 23,906 lines. The separate [audit driver](lean/SheehanAudit.lean) is run against those libraries. The repository-wide aggregate and unrelated projects are outside the build. The intentionally missing module returned 1 with `Could not find any oleans for: MathProofs.Sheehan.DoesNotExist`. The pinned single-core replay exited 0 after 162.37 seconds. The set of verbose `replaying` lines agreed exactly with the build list, including the umbrella and all three combinatorics modules.

| Module | Lean exit | Kernel replay |
|---|---:|---|
| `MathProofs.Sheehan.Multigraph` | 0 | replayed |
| `MathProofs.Sheehan.Thomason` | 0 | replayed |
| `MathProofs.Sheehan.PortCut` | 0 | replayed |
| `MathProofs.Sheehan.SixCut` | 0 | replayed |
| `MathProofs.Sheehan.FourCutSwitching` | 0 | replayed |
| `MathProofs.Sheehan.EightCutRectangles` | 0 | replayed |
| `MathProofs.Sheehan.EightCutParity` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.RupKernel` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Tables` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.ModelReduction` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit00` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit01` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit02` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit03` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit04` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit05` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit06` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit07` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit08` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit09` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit10` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit11` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit12` | 0 | replayed |
| `MathProofs.Sheehan.EightCutCert.Unsat` | 0 | replayed |
| `MathProofs.Sheehan.WeakDomination` | 0 | replayed |
| `MathProofs.Sheehan.QuarticPacking` | 0 | replayed |
| `MathProofs.Sheehan.EightCutShort` | 0 | replayed |
| `MathProofs.Sheehan.VertexConnectivity` | 0 | replayed |
| `MathProofs.Sheehan.WeakConnectivity` | 0 | replayed |
| `MathProofs.Sheehan.Main` | 0 | replayed |
| `MathProofs.Sheehan` | 0 | replayed |
| `Mathproofs.Combinatorics.SheehanOddGuardModule` | 0 | replayed |
| `Mathproofs.Combinatorics.SheehanBothFixedMatchings` | 0 | replayed |
| `Mathproofs.Combinatorics.SheehanFixtureConnectivity` | 0 | replayed |

The audit exited 0. It checks the count of modules and uses `Lean.collectAxioms` on the constant names in each module's data, including private lemmas and generated tables. The following is the verbatim audit output.

```text
'Sheehan.Multigraph.berman_even_spanningTree_decomps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.thomason_fourRegular_parity_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.sixCut_twoCycle_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.fourCut_unconditional_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.FourCut.fourCut_aligned_two_one_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.FourCut.fourCut_repeated_ports_two_one_second_hamilton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Sheehan.eightCut_rectangles_pool_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutRectangles.oddShore_realization_second_hamilton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Sheehan.EightCutParity.eightCut_to_parity_data' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCut_to_parity_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCert.parityModel_to_canonical_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCert.origClause_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCert.checkRange_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCutParityModel_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutParity.eightCut_support_second_hamilton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.eightCut_support_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutShort.supported_split_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.eightCut_short_shore_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.eightCut_four_vertex_shore_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.weakDomination_exponential_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.packing_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.packing_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.weakObsGraph_fourVertexConnected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.WeakDomination.connected_exp_weak_dom_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound]
'SheehanOddGuardModule.no_nonempty_local_guard' depends on axioms: [propext, Quot.sound]
'SheehanBothFixedMatchings.fixed_matchings_certificate' does not depend on any axioms
'SheehanBothFixedMatchings.alternate_certificate' does not depend on any axioms
'Sheehan.FourVertexConnected.of_routes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SheehanBothFixedMatchings.fixture_fourRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
'SheehanBothFixedMatchings.fixture_fourVertexConnected' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.Sheehan.Multigraph 143
MathProofs.Sheehan.Thomason 137
MathProofs.Sheehan.PortCut 173
MathProofs.Sheehan.SixCut 141
MathProofs.Sheehan.FourCutSwitching 345
MathProofs.Sheehan.EightCutRectangles 896
MathProofs.Sheehan.EightCutParity 289
MathProofs.Sheehan.EightCutCert.RupKernel 221
MathProofs.Sheehan.EightCutCert.Tables 786
MathProofs.Sheehan.EightCutCert.ModelReduction 556
MathProofs.Sheehan.EightCutCert.Orbit00 185
MathProofs.Sheehan.EightCutCert.Orbit01 87
MathProofs.Sheehan.EightCutCert.Orbit02 277
MathProofs.Sheehan.EightCutCert.Orbit03 135
MathProofs.Sheehan.EightCutCert.Orbit04 228
MathProofs.Sheehan.EightCutCert.Orbit05 133
MathProofs.Sheehan.EightCutCert.Orbit06 268
MathProofs.Sheehan.EightCutCert.Orbit07 167
MathProofs.Sheehan.EightCutCert.Orbit08 133
MathProofs.Sheehan.EightCutCert.Orbit09 153
MathProofs.Sheehan.EightCutCert.Orbit10 260
MathProofs.Sheehan.EightCutCert.Orbit11 73
MathProofs.Sheehan.EightCutCert.Orbit12 264
MathProofs.Sheehan.EightCutCert.Unsat 4
MathProofs.Sheehan.WeakDomination 272
MathProofs.Sheehan.QuarticPacking 9
MathProofs.Sheehan.EightCutShort 77
MathProofs.Sheehan.VertexConnectivity 12
MathProofs.Sheehan.WeakConnectivity 35
MathProofs.Sheehan.Main 13
MathProofs.Sheehan 0
Mathproofs.Combinatorics.SheehanOddGuardModule 7
Mathproofs.Combinatorics.SheehanBothFixedMatchings 25
Mathproofs.Combinatorics.SheehanFixtureConnectivity 23
MODULES=34 DECLARATIONS=6527 NONSTANDARD=0
```

### Scope, integrity and paper checks

```bash
if rg -nw 'sorry|admit|native_decide' lean/MathProofs/Sheehan \
  lean/MathProofs/Sheehan.lean lean/Mathproofs/Combinatorics/Sheehan*.lean lean/SheehanAudit.lean; then
  exit 1
else
  test "$?" -eq 1
fi
git_no_hooks diff --quiet 7d980fd74 HEAD -- research/reports/2026-11-29-sheehan-three-cut \
  research/reports/sheehan-bicirc-switch-radius research/reports/sheehan-six-cut \
  lean/Mathproofs/Combinatorics/{SheehanOddGuardModule,SheehanBothFixedMatchings}.lean
git_no_hooks diff --check f0a66022fe9b7eec848bc0075aabe561c883d7dc HEAD -- lean CONTENTS.md preprints/sheehan-hamilton-switching-cuts VERIFY-149.md
```

The token scan returned 1 (no matches), including comments. The original dossier and two original modules were byte-for-byte unchanged (diff exit 0). Scoped whitespace checks returned 0. The full branch comparison returned 2 from whitespace in 33 inherited research files, all in the unchanged paths above.

I compiled the document in an isolated directory that initially contained only a copy of the source. The locally installed image ID was `sha256:67fe0ccc0ff2305d6fcb3652977d377b901bb7bd96904b6765835935574992e1`.

```bash
P=preprints/sheehan-hamilton-switching-cuts
mkdir "$S/tex"
cp "$P/paper.tex" "$S/tex/"
guard_disk
docker run --rm --pull=never --network none --cap-drop ALL --security-opt=no-new-privileges \
  -e SOURCE_DATE_EPOCH=1797120000 -e FORCE_SOURCE_DATE=1 \
  -v "$(realpath "$S/tex"):/work" -w /work --entrypoint /bin/sh \
  alexgshaw/overfull-hbox:20251031 -ec \
  'for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex > "pass$i.log"; done'
cmp "$S/tex/paper.pdf" "$P/paper.pdf"
pdfinfo "$P/paper.pdf"
pdffonts "$P/paper.pdf"
pdftotext -layout "$P/paper.pdf" "$S/tex/paper.txt"
pdftoppm -scale-to 430 -png "$P/paper.pdf" "$S/tex/last"
sha256sum "$P/paper.tex" "$P/paper.pdf"
python3 - "$P/paper.tex" > "$S/PaperNames.lean" <<'PY'
import re, sys
print('import MathProofs.Sheehan')
for mod in ['SheehanBothFixedMatchings', 'SheehanFixtureConnectivity', 'SheehanOddGuardModule']:
    print('import Mathproofs.Combinatorics.' + mod)
for name in sorted(set(x.replace(r'\_', '_') for x in re.findall(r'\\lean\{([^}]+)\}', open(sys.argv[1]).read()))):
    print('#check ' + name)
PY
guard_disk
"$bin/lean" --trust=0 -DwarningAsError=true "$S/PaperNames.lean"
flock -u 9
```

All three passes and the PDF checks exited 0. Repeating the three passes gave the same bytes. Nine pages, 16 embedded Type 1 fonts, no overfull boxes or unresolved references. TeX reported twelve underfull boxes. The declaration check exited 0 for all 131 distinct names in 140 references.

```text
2db2e1a6bcb63d605987e90b4d6cc1f37ec781964f00c04115c8c2df3ee9c7b3  preprints/sheehan-hamilton-switching-cuts/paper.tex
55be9bf4ded1860e6125b445658ab9f3a67d56ee4323f6151a7855e43791d0c9  preprints/sheehan-hamilton-switching-cuts/paper.pdf
```
