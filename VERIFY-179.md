# PR #179 · Erdős #151 at H = 13

**PARTIAL.** For every order n ≥ 63 the [Lean theorem](lean/MathProofs/Erdos151/Main.lean) reduces the K₄-free clique-transversal bound to **two local Ramsey bounds**. Both are explicit hypotheses. The graph constructions, cubic exclusion and mixed-link argument are now proved. The requested headline with just the order, clique and H hypotheses remains open in Lean.

[Paper](preprints/erdos151-h13/paper.pdf) · [Manuscript](preprints/erdos151-h13/paper.md) · [Proof map](lean/docs/erdos151-h13.md) · [Independent finite checks](preprints/erdos151-h13/checks/README.md)

## Scope and provenance

The incoming commit was `2ce3ae429ace9970530e03882ae1697c525a1690`. Merge `dacfea7c2074b4d456bf923de8395b1dfee8961d` incorporated master `c6deddc7dcd84b5b1845a59a65c07b5e27277985` through PR #175. The incoming delta comprised 1,334 files under research. It had no mirrored paper, library import or manuscript entry. The merge preserved the entire incoming dossier, and the manuscript list, Lean tree and preprints matched master before the new entry was added.

The original four library modules and the dossier compatibility fix are in `f3498bb965ec806af1b174a44ce662919bc4e86a`. Merge `fccf1978a7c0b1c00e03491a2ed9c70f8e05e3d5` then incorporated master `4878de56ffe45e21be6515e31cc0b6d5fdceb5c4` through PR #178. Merge `60751cc2e95bc234bf60c9a9b3ca28fb85a97939` incorporated master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through PR #180. Finally, `f1f40ee6771e8a05d2c46618cce7c7e004fd3bf2` included master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` through PR #177. The merges retain all earlier imports and manuscript entries. The family tree `lean/MathProofs/Erdos151` was `3711d9bcb232706ad20e4ce63b49ee1dc3c7b75d` throughout the updates from master.

The formalization starts from `2f2181fcf7681ba8bb579b9e64e1940a43e26857`. Proof commit `45e0f0c2b6a11dd01707f5f5112917db23d87588` has family tree `a1c309dc4310703ab22856472947ff4f5cc6cedc`. The original dossier is unchanged since that revision. The earlier two-anchor proof for n ≥ 65 and the separate square argument at 64 led to one matching argument that works for the cubic case at every order. The final proof uses the matching argument.

The [order-63 overview](research/erdos151-order63-complete/README.md), [order-64 proof](research/erdos151-order64-complete/ORDER64.md) and [argument for n ≥ 65](research/erdos151-corrected-finite-band/through65/PROOF.md) distinguish written proofs from their Lean components. The original [charge lemma](research/erdos151-order63-complete/Charge.lean) assumes conservation, net deficit and local bounds. The [48-vertex file](research/erdos151-order64-complete/Residual48.lean) assumes the Ramsey property and proves separate consequences. Neither proves the headline. The [corrected band](research/erdos151-corrected-finite-band/README.md) supersedes the order-53 single-cone argument. The later order-61 and order-62 investigations and the unrestricted conjecture lie outside this verdict.

## Comparing statements

Use the [pinned definitions](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/README.md). H(n) is the largest size of an independent set guaranteed in every triangle-free graph on n vertices. A transversal meets every inclusion-maximal clique of size at least two. The target for a K₄-free host G is

$$ n ≥ 63, \qquad H(n)=13 \quad\Longrightarrow\quad \tau(G) ≤ n-13. $$

Here n is the full vertex count, including isolates. There is no assumption that H(63) or H(64) actually equals 13. `H13 V` means the size-13 guarantee holds on V and the size-14 guarantee fails. `reduced_bound` needs only the first guarantee. The complement of a set containing neither a triangle nor an original lone edge meets the required cliques. Lone status is always measured in G, even after deletion.

The [graph definitions](lean/MathProofs/Erdos151/Graph.lean) use finite sets of vertices of the original host. In particular `Transversal` quantifies over actual inclusion-maximal cliques. The proof uses a neighborhood at a vertex of degree at least 13 and an augmented color in the good-coloring case. For the remaining bounded noncolorable case it selects a minimal subgraph by edge deletion on the same type of vertices.

## Remaining hypotheses

Lean reports the following type for the new theorem. The vertex type and its finite instance are implicit.

```lean
Erdos151.reduced_bound {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V)
    (h : Erdos151.H13 V) (ram : Erdos151.RamseyData V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Erdos151.Transversal G T
```

The only argument beyond the target is `ram`. Its two fields are stated using [RamseyOn](lean/MathProofs/Erdos151/Colors.lean). The graph C ranges over **all** simple graphs on V, independently of G.

| Field | Exact obligation | Published sufficient bound |
| --- | --- | --- |
| `at28` | For every 34-set R and C triangle-free on R, each 28-subset U of R contains an independent 8-subset in C. | [McKay and Zhang, R(3,8) = 28](https://users.cecs.anu.edu.au/~bdm/papers/McKayRamsey_R38.pdf) |
| `at41` | For every 48-set R and C triangle-free on R, each 41-subset U of R contains an independent 10-subset in C. | [Angeltveit, R(3,10) ≤ 41](https://arxiv.org/abs/2401.00392) |

Neither field has a Lean proof here. The [SAT and computer algebra certificate work](https://www.ijcai.org/proceedings/2025/0292.pdf#page=7) identifies the remaining encoding and clause-validation steps in its R(3,8) verification. The [pinned Palomar project](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/README.md) takes the 28-vertex bound as an input. I found no proof of either field that could be replayed with the repository pin and the permitted axioms.

## What changed since verify-179

The [previous theorem](lean/MathProofs/Erdos151/Reduction.lean) `conditional_bound` is preserved for comparison. Its `supply` returned `Inputs`, including nine transfer fields and three construction fields. The new proof takes a shorter route. No proof of the full original `Inputs` structure is claimed.

* [Core](lean/MathProofs/Erdos151/Core.lean) proves minimum active degree eight and minimum core codegree two by coloring an omitted star or edge. [Mean](lean/MathProofs/Erdos151/Mean.lean) proves the triangle count by a rational linear map and the [sign argument used in Palomar](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/BikovAndSeymour.lean). Independent pairs outside the opposite neighborhood give [two legal anchors](lean/MathProofs/Erdos151/Anchors.lean).
* [Residual](lean/MathProofs/Erdos151/Residual.lean) and [Uncolored](lean/MathProofs/Erdos151/Uncolored.lean) discharge the graph transfers at 34, 35, 41, 48 and 49 with the two Ramsey inputs. `short_route_free` needs no transfers at 56 or 57. The uncolorable branch at those sizes is proved separately. The old interface’s general `cut56` and `active57` claims remain unproved and are unnecessary for `reduced_bound`.
* [WheelMatch](lean/MathProofs/Erdos151/WheelMatch.lean) proves Hall’s inequality for the triangles outside an induced wheel. [WheelPaint](lean/MathProofs/Erdos151/WheelPaint.lean) extends alternating spoke colors and excludes an all-codegree-three core. Together with the mean this forces an edge with at least four common neighbors. The two anchors leave a protected 48-set at every order from 64.
* At 63 the [star deletion](lean/MathProofs/Erdos151/Star.lean) and [overlap exclusion](lean/MathProofs/Erdos151/Zone.lean) implement the relevant arguments of the [original mixed proof](research/erdos151-order63-complete/MIXED_FINISH.md). [Incidence](lean/MathProofs/Erdos151/Incidence.lean) and [HighMarks](lean/MathProofs/Erdos151/HighMarks.lean) replace the finite census with counts in an arbitrary link. [Balance](lean/MathProofs/Erdos151/Balance.lean) derives all three local restrictions needed by [Mixed](lean/MathProofs/Erdos151/Mixed.lean). Thus `plan_sixtythree` and `plan_sixtyfour` require no numerical Ramsey arguments and no link hypotheses.

The detailed [proof map](lean/docs/erdos151-h13.md) gives the module dependencies. The [paper](preprints/erdos151-h13/paper.pdf) gives the counting argument and the exact short routes. All the formal results above are about actual graphs, including the construction of the transversal as a finite set.

## Independent checks

The [two independent checkers and coverage arguments](preprints/erdos151-h13/checks/README.md) use only the Python standard library. No incoming checker, fetched script or hook was run. Lean does not import these outputs.

| Check | Result |
| --- | --- |
| Mixed links at 8, 9 and 10 | 71, 305 and 1,853 generated. The filters retain 44, 122 and 392. Exactly two links have negative deficit. |
| High-edge matchings | 10 balanced marked objects, 2,400 ordered bijections, 64 survivors and one link type. Both pairing conclusions held. |
| Locally Wagner | 4,510 rooted covers. Propagation rejects 4,505 and the outer layer rejects two. The remaining three saturated graphs have orders 17, 17 and 21. All three explicit colorings pass on every triangle. |
| Double-cone square | 1,361 covers. Of these, 1,342 give an immediate witness, 18 are inconsistent and one yields a witness after propagation. |

These results belong to the independent verification of the research dossier at the predecessor revision. The diagram reference has been updated to page 9. No computation from these programs is needed for the new graph proofs. The support-size and density estimates used in the original arguments are also unnecessary.

## Fresh Lean verification

The toolchain on nibbles was the repository pin Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). All nine dependency revisions matched the manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The runs used an exclusive lock on `/tmp/math-lean-build.lock`, checked free space before compilation and used fresh output directories with no prebuilt project modules.

The incoming `Residual48.lean` used the deprecated `Symmetric` name and an unavailable `Irreflexive` name. The only source change in the dossier spells out the same predicates under binders and updates the corresponding checksum. All 49 checksum entries across the seven manifests of the corrected band, H13 remaining, order-63 complete and order-64 complete directories matched after that change.

From 14:06:16 to 14:06:47 UTC on 15 December 2026, all 30 dossier files compiled with warnings treated as errors. The 202 named queries cover 134 theorems and 68 definitions. The transitive audit counted 482 declaration occurrences, including generated names, with zero nonstandard axioms. These are per-file totals across separate builds. Duplicate copies of Boundary and Amortization are included. There are 28 distinct file contents. The supporting files for smaller orders are included in this build audit only.

Of the 202 named dossier declarations, 39 use no axioms, nine use only `propext`, 72 use `propext` and `Quot.sound`, and 82 use those two plus `Classical.choice`. Across the 482 occurrences, the corresponding counts are 176, 20, 154 and 132. A new scan of all 30 dossier files and 22 library files found no occurrences of `sorry`, `admit`, `native_decide` or an `axiom` declaration.

The fresh library build and kernel replay ran from 18:13:31 to 18:14:32 UTC on 2026-12-15. Free space stayed above 472 GB. Lean compiled all 22 family modules with warnings treated as errors. I inspected the theorem parameters, printed axiom dependencies for every named declaration, ran `Lean.collectAxioms` over the complete module tables and replayed each module separately with `leanchecker`. The input checksums before compilation and after replay matched. This covers the PR family and its dependencies. Unrelated modules in the umbrella are outside the audit.

| Module | Named declarations | Including generated entries |
| --- | ---: | ---: |
| Graph | 15 | 19 |
| Colors | 14 | 35 |
| Mixed | 11 | 25 |
| Reduction | 17 | 64 |
| Links | 10 | 24 |
| Core | 18 | 25 |
| Residual | 15 | 33 |
| Mean | 16 | 36 |
| Anchors | 8 | 20 |
| Uncolored | 5 | 13 |
| Later | 11 | 21 |
| Small | 5 | 15 |
| Wheel | 9 | 34 |
| WheelCut | 16 | 35 |
| WheelMatch | 6 | 14 |
| WheelPaint | 9 | 19 |
| Star | 16 | 43 |
| Zone | 13 | 35 |
| Incidence | 9 | 31 |
| HighMarks | 5 | 14 |
| Balance | 7 | 30 |
| Main | 6 | 24 |
| **Total** | **241** | **609** |

The named declarations comprise 183 theorems, 50 definitions, 7 structures and 1 inductive type. The 609 module entries represent 608 distinct names. Colors and Mixed both emit `Erdos151.neighborsIn.eq_1`, which accounts for the single repeated occurrence. The audit found **zero nonstandard axioms**. The new `reduced_bound` depends on exactly `propext`, `Classical.choice` and `Quot.sound`. The explicit parameter `ram` remains part of its type.

| Transitive axiom set | Named | Module entries | Distinct names |
| --- | ---: | ---: | ---: |
| None | 6 | 13 | 13 |
| `propext` | 0 | 3 | 3 |
| `Quot.sound`, `propext` | 1 | 16 | 16 |
| `Classical.choice`, `Quot.sound`, `propext` | 234 | 577 | 576 |

## Paper

The [paper](preprints/erdos151-h13/paper.pdf) presents the conditional reduction. Its [source and reproduction instructions](preprints/erdos151-h13/README.md) are in the same directory. Two empty build directories received only the manuscript and renderer. Both PDFs matched each other and the mirrored file byte for byte. I checked all ten A4 pages, including the eight-vertex diagram and both residual tables. All fonts are embedded.

| File | SHA-256 |
| --- | --- |
| `paper.pdf` (10 pages, 126,197 bytes) | `25ad1e3c354ecc33099019f0ec4313075d4e3784e365070881b2dc21421a68e2` |
| `paper.md` | `bf25b41668b42d0953d6d1b4f57a5a55c5b366c95d77ee099c4df79aeb084f35` |
| `render.py` | `20babb06495848d380c8a0ffda64b52f6939bd9d9fc232c0dbe0801f30ff7ed3` |

## Reproducing the Lean audit

Use `lean/` at the verified revision. Set `DEPS` to a directory with an identical manifest, toolchain and already built dependency packages, and `WORK` to a writable scratch directory. The following uses the existing nibbles lock. Only dependency libraries and the new outputs are on the project search path. There is no invocation of the repository Lake file.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
exec 9</tmp/math-lean-build.lock
flock -x 9
guard_space() {
  for volume in "$PWD" "$WORK"; do
    test "$(df -B1 --output=avail "$volume" | tail -1)" -ge 107374182400
  done
}
guard_space
lean --version
cmp lean-toolchain "$DEPS/lean-toolchain"
cmp lake-manifest.json "$DEPS/lake-manifest.json"
python3 -IB - "$DEPS" <<'PY'
import json, pathlib, subprocess, sys
for package in json.loads(pathlib.Path('lake-manifest.json').read_text())['packages']:
    repo = pathlib.Path(sys.argv[1]) / '.lake/packages' / package['name']
    rev = subprocess.check_output(['git', '-C', repo, 'rev-parse', 'HEAD'], text=True)
    assert rev.strip() == package['rev']
PY
out=$(mktemp -d "$WORK/erdos151.XXXXXXXX")
family=MathProofs/Erdos151
mkdir -p "$out/$family"
export TMPDIR="$out" LEAN_PATH="$(lean --print-prefix)/lib/lean"
for pkg in mathlib batteries aesop Qq importGraph LeanSearchClient plausible proofwidgets; do
  LEAN_PATH="$LEAN_PATH:$DEPS/.lake/packages/$pkg/.lake/build/lib/lean"
done
LEAN_PATH="$LEAN_PATH:$out"
sha256sum "$family"/*.lean > "$out/sources"
if grep -Enw 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern' "$family"/*.lean; then exit 1; fi
for module in Graph Colors Mixed Reduction Links Core Residual Mean Anchors Uncolored Later Small Wheel WheelCut WheelMatch WheelPaint Star Zone Incidence HighMarks Balance Main; do
  guard_space
  lean -j2 -DwarningAsError=true -R . -o "$out/$family/$module.olean" "$family/$module.lean"
done
{
  echo 'import MathProofs.Erdos151.Main'
  echo 'import Lean.CoreM'
  echo 'import Lean.Util.CollectAxioms'
  awk '/^(theorem|lemma|def|structure|inductive) / {print "#print axioms Erdos151." $2}' "$family"/*.lean
  cat <<'LEAN'
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut modules := 0
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.Erdos151).isPrefixOf mod then
      modules := modules + 1
      IO.println s!"{mod} {data.constNames.size}"
      for n in data.constNames do
        count := count + 1
        for ax in (← collectAxioms n) do
          unless std.contains ax do
            throwError "unexpected axiom {ax} in {n}"
  unless modules == 22 && count == 609 do
    throwError "unexpected module or declaration count"
LEAN
} > "$out/Audit.lean"
guard_space
lean -j2 -DwarningAsError=true "$out/Audit.lean"
for module in Graph Colors Mixed Reduction Links Core Residual Mean Anchors Uncolored Later Small Wheel WheelCut WheelMatch WheelPaint Star Zone Incidence HighMarks Balance Main; do
  guard_space
  LEAN_NUM_THREADS=1 taskset -c 12 leanchecker -v "MathProofs.Erdos151.$module"
done
sha256sum -c "$out/sources"
```

For the separate archival run, enumerate `research/erdos151-*/**/*.lean` recursively. Treat each containing directory as a separate module root with its own empty output and use the same pinned dependencies. Compile `Support30Scalars` before its companion `Audit`. Use the file stem for the module name, import that module in a fresh driver, print axioms for its theorems and definitions in their declared namespace and match the exact module name in the transitive audit. Separate roots avoid collisions between repeated names such as `Counts`.
