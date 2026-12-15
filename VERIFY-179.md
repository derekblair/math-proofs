# PR #179 · Erdős #151 at H = 13

**PARTIAL.** The proposed clique-transversal bound is conditional in Lean. The remaining argument concerns K₄-free graphs on at least 63 vertices of maximum degree at most 12 that admit no good edge coloring. The [new theorem](lean/MathProofs/Erdos151/Main.lean) explicitly requests the residual results and core constructions for that case. The numerical hypothesis H(n) = 13 alone does not supply these proofs in this development.

[Paper](preprints/erdos151-h13/paper.pdf) · [Manuscript](preprints/erdos151-h13/paper.md) · [Proof map](lean/docs/erdos151-h13.md) · [Independent finite checks](preprints/erdos151-h13/checks/README.md)

## Scope and provenance

The incoming commit was `2ce3ae429ace9970530e03882ae1697c525a1690`. Merge `dacfea7c2074b4d456bf923de8395b1dfee8961d` incorporated master `c6deddc7dcd84b5b1845a59a65c07b5e27277985` through PR #175. The incoming delta comprised 1,334 files under research. It had no mirrored paper, library import or manuscript entry. The merge preserved the entire incoming dossier, and the manuscript list, Lean tree and preprints matched master before the new entry was added.

The four library modules and the dossier compatibility fix are in `f3498bb965ec806af1b174a44ce662919bc4e86a`. Merge `fccf1978a7c0b1c00e03491a2ed9c70f8e05e3d5` then incorporated master `4878de56ffe45e21be6515e31cc0b6d5fdceb5c4` through PR #178. Merge `60751cc2e95bc234bf60c9a9b3ca28fb85a97939` incorporated master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through PR #180. Finally, `f1f40ee6771e8a05d2c46618cce7c7e004fd3bf2` included master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` through PR #177. The merges retain all earlier imports and manuscript entries. The family tree `lean/MathProofs/Erdos151` is `3711d9bcb232706ad20e4ce63b49ee1dc3c7b75d` throughout the updates from master.

The [order-63 overview](research/erdos151-order63-complete/README.md), [order-64 proof](research/erdos151-order64-complete/ORDER64.md) and [argument for n ≥ 65](research/erdos151-corrected-finite-band/through65/PROOF.md) distinguish written proofs from their Lean components. The original [charge lemma](research/erdos151-order63-complete/Charge.lean) assumes conservation, net deficit and local bounds. The [48-vertex file](research/erdos151-order64-complete/Residual48.lean) assumes the Ramsey property and proves separate consequences. Neither proves the headline. The [corrected band](research/erdos151-corrected-finite-band/README.md) supersedes the order-53 single-cone argument. The later order-61 and order-62 investigations and the unrestricted conjecture lie outside this verdict.

## Comparing statements

Use the [pinned definitions](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/README.md). H(n) is the largest size of an independent set guaranteed in every triangle-free graph on n vertices. A transversal meets every inclusion-maximal clique of size at least two. The target for a K₄-free host G is

$$ n ≥ 63, \qquad H(n)=13 \quad\Longrightarrow\quad \tau(G) ≤ n-13. $$

Here n is the full vertex count, including isolates. There is no assumption that H(63) or H(64) actually equals 13. `H13 V` means the size-13 guarantee holds on V and the size-14 guarantee fails. `free_thirteen` needs only the first guarantee. The complement of a set containing neither a triangle nor an original lone edge meets the required cliques. Lone status is always measured in G, even after deletion.

The following steps are now proved in the mirrored library.

* [Graph](lean/MathProofs/Erdos151/Graph.lean) proves the neighborhood, complement, and anchor-gluing lemmas. [Colors](lean/MathProofs/Erdos151/Colors.lean) augments each color with original lone edges, proves triangle freedom and transfers independent sets to free sets. The high-degree and good-coloring branches need no additional graph inputs.
* `protected_residual` proves the colorable-residual step on an actual subset of the host. It derives minimum degree d from the Ramsey input on m vertices when the subset has m + d vertices and lacks a free (k + 1)-set. The two augmented degrees add to q + l, where q is the residual degree and l counts incident original lone edges in the residual. A cap below 2d gives a contradiction.
* [Mixed](lean/MathProofs/Erdos151/Mixed.lean) discharges the original charge-conservation premise. Each negative site sends along its unique high edge. Summing the matrix in both orders gives conservation, and summing the codegree deficits gives the required net sign from the mean input. Local capacity then forces balance everywhere. The pairing rule yields adjacent low marks at a common neighbor whose balanced link must also have a high mark, contradicting the second clause of that rule.
* [Main](lean/MathProofs/Erdos151/Main.lean) selects an edge-minimal noncolorable subgraph on the same vertex set by finite descent. It combines the seven residual routes, rules out a core satisfying `MixedCase`, splits the three order ranges and proves the conditional bound.

## Remaining hypotheses

The exact additional argument of `Erdos151.conditional_bound` is

```lean
supply : Bounded G → ∀ F, Core G F → Inputs G F
```

`Bounded` means maximum degree at most 12. `Core` means F is a subgraph of G, has no good edge coloring, and is minimal with that property. A good coloring partitions edges into two triangle-free colors. The following are **all nine** fields of `Inputs.transfers`. R is a vertex subset, an active vertex meets an F-edge, and a free set is measured in G.

| Field | Proof still required |
| --- | --- |
| `active57` | Every 57-set with an active vertex contains a free 12-set. |
| `cut56` | For n ≤ 64, every 56-set whose complement has a universal vertex contains a free 12-set. |
| `active49` | Every 49-set with an active vertex contains a free 11-set. |
| `ramsey41` | Inside each 48-set, every 41-subset of a graph triangle-free there contains an independent ten. |
| `uncolored48` | Every 48-set with no good coloring contains a free 11-set. |
| `star41` | Every 41-set contains a free ten. |
| `active35` | Every 35-set with an active vertex contains a free nine. |
| `ramsey28` | Inside each 34-set, every 28-subset of a graph triangle-free there contains an independent eight. |
| `uncolored34` | Every 34-set with no good coloring contains a free nine. |

A `Plan` gives disjoint anchors A and residual R. Each anchor has independent neighbors in their union and no original lone edge to another vertex in the union. A route specifies the applicable residual conditions and requires |A| plus the promised free size to equal 13. At 48 the witness needs q ≤ 9 and l ≤ 4. At 34 it needs q + l ≤ 11. The remaining three fields of `Inputs` are these constructions.

| Field | Proof still required |
| --- | --- |
| `at63` | If there is no plan, prove all six `MixedCase` fields below. This entails the large-codegree and cubic-case reductions, including the link and overlap conditions in the [first reduction](research/erdos151-order63-complete/PROOF.md) and [mixed case](research/erdos151-order63-complete/MIXED_FINISH.md). |
| `at64` | Construct a plan. The dossier uses a universal deletion of size at most eight, a two-anchor deletion with a protected 48-set, or the [cubic star](research/erdos151-h13-remaining/CUBIC64.md) and [Wagner square](research/erdos151-h13-remaining/SQUARE34.md) arguments. |
| `later` | For every n ≥ 65 construct a plan. The dossier uses a one- or two-anchor deletion costing at most eight or sixteen vertices, respectively, or four anchors on a square costing at most thirty with an active vertex retained. The cyclic overlap lemma alone does not construct those sets. |

At order 63, a plan-free core still needs (1) an edge of F-codegree four, (2) every F-edge codegree between two and four, (3) nonnegative sum of codegree minus three over ordered F-incidences, (4) exactly one high mark at each negative-deficit site, (5) deficit strictly greater than inflow at every receiver, and (6) the pairing rule at balance. The rule requires a common neighbor low at both ends of each high edge and excludes adjacent lows in every link with a high mark. These conditions are respectively `high`, `range`, `mean`, `single`, `capacity` and `coupling`. Proving them requires justifying the local filters, all relevant graph classifications and their application to the selected core.

## Independent checks

The [two new checkers and coverage arguments](preprints/erdos151-h13/checks/README.md) use only the Python standard library. No incoming checker, fetched script or hook was run. Lean does not import these outputs.

| Check | Result |
| --- | --- |
| Mixed links at 8, 9 and 10 | 71, 305 and 1,853 generated. The filters retain 44, 122 and 392. Exactly two links have negative deficit. |
| High-edge matchings | 10 balanced marked objects, 2,400 ordered bijections, 64 survivors and one link type. Both pairing conclusions held. |
| Locally Wagner | 4,510 rooted covers. Propagation rejects 4,505 and the outer layer rejects two. The remaining three saturated graphs have orders 17, 17 and 21. All three explicit colorings pass on every triangle. |
| Double-cone square | 1,361 covers. Of these, 1,342 give an immediate witness, 18 are inconsistent and one yields a witness after propagation. |

The numerical inputs were checked against [Angeltveit](https://arxiv.org/abs/2401.00392) for R(3,10) ≤ 41, [McKay and Zhang](https://users.cecs.anu.edu.au/~bdm/papers/McKayRamsey_R38.pdf) for R(3,8) = 28, [Bikov and Nenov, Theorem 1.2](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf) for the 21-vertex support bound and [Goedgebeur and Radziszowski](https://arxiv.org/pdf/1210.5826) for the edge lower bounds 237 at (11,49), 283 at (12,56), 299 at (12,57) and 140 at (9,35). They remain external to the formal development. The pinned small-link extension, minimum core degree eight, minimum F-codegree two, triangle count, other residual and classification arguments are also outside the present kernel proofs.

## Fresh Lean verification

The toolchain on nibbles was the repository pin Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). All nine dependency revisions matched the manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The runs used an exclusive lock on `/tmp/math-lean-build.lock`, checked free space before compilation and used fresh output directories with no prebuilt project modules.

The incoming `Residual48.lean` used the deprecated `Symmetric` name and an unavailable `Irreflexive` name. The only source change in the dossier spells out the same predicates under binders and updates the corresponding checksum. All 49 checksum entries across the seven manifests of the corrected band, H13 remaining, order-63 complete and order-64 complete directories matched after that change.

From 14:06:16 to 14:06:47 UTC on 15 December 2026, all 30 dossier files compiled with warnings treated as errors. The 202 named queries cover 134 theorems and 68 definitions. The transitive audit counted 482 declaration occurrences, including generated names, with zero nonstandard axioms. These are per-file totals across separate builds. Duplicate copies of Boundary and Amortization are included. There are 28 distinct file contents. The supporting files for smaller orders are included in this build audit only.

Of the 202 named dossier declarations, 39 use no axioms, nine use only `propext`, 72 use `propext` and `Quot.sound`, and 82 use those two plus `Classical.choice`. Across the 482 occurrences, the corresponding counts are 176, 20, 154 and 132. A source scan of all 30 dossier files and all four library files found zero occurrences of `sorry`, `admit`, `native_decide` or an `axiom` declaration.


At 14:50:49 UTC on 15 December 2026 I started the clean library build, with more than 472 GB free. I compiled with warnings treated as errors, imported the top-level theorem, inspected the hypothesis types and definitions, ran `#print axioms` for every source declaration and collected transitive axiom dependencies for each module entry. Each module passed a separate `leanchecker` kernel replay. Source checksums before compilation and after replay matched. This audit covers the PR family and its imports. The unrelated families in the repository umbrella were outside this run.

| Module | Named declarations | With generated entries |
| --- | ---: | ---: |
| Graph | 15 | 19 |
| Colors | 14 | 35 |
| Mixed | 11 | 25 |
| Main | 17 | 64 |
| Total | 57 | 143 |

There are 28 theorems, 24 definitions, four structures and one inductive type. Of these 57 declarations, four use no axioms and 53 use exactly `propext`, `Classical.choice` and `Quot.sound`. The latter group includes `conditional_bound`. Its `supply` parameter is a theorem hypothesis. An axiom audit alone cannot establish it.

The first count check expected globally unique names across the four module tables. Both Colors and Mixed independently emit the equation lemma `Erdos151.neighborsIn.eq_1`. Thus the 143 occurrences represent 142 distinct names. Seven names use no axioms, one uses only `propext` and 134 use the standard three. There are zero nonstandard dependencies.

I reran the entire library build and kernel replay from 15:33:08 to 15:33:20 UTC on the same day, this time also importing Colors and Mixed in separate processes. The generated lemma printed exactly the three standard axioms in each. The two complete audit logs and the two source checksum lists matched byte for byte. Free space stayed above 472 GB. After incorporating PR #177, I checked the final sources against the same checksums and verified identical toolchain and dependency pins.

## Paper

The [mirrored paper](preprints/erdos151-h13/paper.pdf) is a new account of the conditional reduction. Its [source and reproduction instructions](preprints/erdos151-h13/README.md) are in the same directory. Two independent, empty build directories received only the manuscript and renderer. Both runs finished under the lock at 15:33 UTC on 15 December 2026. The PDFs matched each other and the committed file byte for byte. I checked all four rendered A4 pages, including the eight-vertex figure and the residual table. All fonts are embedded.

| File | SHA-256 |
| --- | --- |
| `paper.pdf` (4 pages, 98,989 bytes) | `d2536f0754f05dfe6a6dfb0ca520a514637940d1bd20cf879600446e0eee6ae3` |
| `paper.md` | `d2e80e730f300d81f5357e23788747d200e5a2b94f0f4bab6f029b45d5443560` |
| `render.py` | `add48b1c550472b7422683efd9451cd782805e9f93d4c5c3db655525533ed649` |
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
for module in Graph Colors Mixed Main; do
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
  unless modules == 4 && count == 143 do
    throwError "unexpected module or declaration count"
LEAN
} > "$out/Audit.lean"
guard_space
lean -j2 -DwarningAsError=true "$out/Audit.lean"
for module in Graph Colors Mixed Main; do
  guard_space
  LEAN_NUM_THREADS=1 taskset -c 12 leanchecker -v "MathProofs.Erdos151.$module"
done
sha256sum -c "$out/sources"
for module in Colors Mixed; do
  guard_space
  printf 'import MathProofs.Erdos151.%s\n#print axioms Erdos151.neighborsIn.eq_1\n' "$module" > "$out/Separate.lean"
  lean -j2 -DwarningAsError=true "$out/Separate.lean"
done
```

For the separate archival run, enumerate `research/erdos151-*/**/*.lean` recursively. Treat each containing directory as a separate module root with its own empty output and use the same pinned dependencies. Compile `Support30Scalars` before its companion `Audit`. Use the file stem for the module name, import that module in a fresh driver, print axioms for its theorems and definitions in their declared namespace and match the exact module name in the transitive audit. Separate roots avoid collisions between repeated names such as `Counts`.
