# Verification of PR #332

**Verdict: PASS at the requested Lean-proof-verified + paper-PDF-made bar.**

All four unchanged dossier Lean modules were freshly compiled at the repository's actual pins with kernel trust level 0. Every module exited 0 in the ordinary warning-reporting build. All 21 public theorems were audited, and their transitive axiom dependencies are subsets of `propext`, `Classical.choice`, and `Quot.sound`. The paper was compiled and visually checked.

**Qualification:** the optional warning-as-error build does **not** pass at the repository pin: four unused-tactic lint diagnostics become errors. Ordinary compilation retains those warnings; no linter was disabled and no proof was edited. The brief's bar is verified proof plus PDF, with zero forbidden proof constructs, not zero cosmetic lint warnings. This PASS must not be represented as a warning-free or warning-as-error PASS.

## Identity and exact scope

- PR head inspected: `03a443b8195c69ad7909a0f69e19885ae993b0bb`.
- Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332`.
- Dossier: `research/dossiers/haar-class-eleven-girth/`.
- Read the dossier README and all four Lean files. There is no separate PROOF file in this dossier.
- No branches switched, no commits, pushes, PR actions, or comments. No installations or Mathlib rebuilds.

The final theorem is `HaarClassEleven.any_ports` (`HaarClassEleven.lean:20`):

```lean
theorem any_ports (nil : L G 11 = ⊥) (r s t : G)
    (hr : r ≠ s) (ht : r ≠ t) (hs : s ≠ t) :
    ∃ k, 4 ≤ k ∧ k ≤ 78 ∧ Even k ∧
      HaarClassElevenGraph.HasPortCycle r s t k
```

Here `G` is an arbitrary group and `L G i = (⊤ : Subgroup G).lowerCentralSeries i`. Thus `L G 0 = G`, `L G i = gamma_(i+1)(G)`, and the hypothesis means `gamma_12(G) = {1}` (nilpotency class **at most** eleven). For every three pairwise distinct original ports, the result supplies a simple even cycle of length between 4 and 78 in the ordinary Haar graph.

This is the complete stated ordinary-cycle bound, not a partial/checkpoint theorem. It assumes neither finiteness, generation by the ports, connectedness, nor a group-order restriction. It does not prove optimality, a cycle of length exactly 78, a power-of-two cycle, a class-twelve bound, priority, or the full Erdős–Gyárfás claim.

Supporting certified results include the literal length (`w_len`); the lower-central bracket bound (`bracket_le`); three explicit identities (`q_id`, `p_id`, `w_id`); membership of P,Q in gamma_5 and D in gamma_7 (`p_layer`, `q_layer`, `delt_layer`); closure of W (`closes`); and extraction/transport of a simple cycle (`extract`, `normalized`, graph-level `any_ports`). The auxiliary graph-level theorem assumes closure, while the final theorem proves it from nilpotence.

## Pins and cached dependencies

The authoritative files `lean/lean-toolchain`, `lean/lakefile.lean`, and `lean/lake-manifest.json` pin:

- Lean `leanprover/lean4:v4.35.0`.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The invoked binary reports:

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

The dossier README and `verify.sh` instead record Lean 4.34.1 / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. They were not used as the current build pin; the script was not run unchanged. The older replay log is historical evidence only. No toolchain or dependency was installed. Existing cached oleans were read through `/home/derekblair/projects/math/math-proofs/lean/.lake/packages/`; the Mathlib entry resolves to `/home/derekblair/lean-cache/mathlib-56a00585/packages/mathlib`.

Each cached checkout HEAD was checked against the PR manifest, with these results:

| Dependency | Expected and observed revision | Result |
|---|---|---|
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` | MATCH |
| plausible | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` | MATCH |
| LeanSearchClient | `d6b4c7be5be75ec4917c873ac50c756dc1436372` | MATCH |
| importGraph | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` | MATCH |
| proofwidgets | `df72b022e558978a1c50264cfc4d7fec86fa8e04` | MATCH |
| aesop | `4a174c490d8707121c4a9290800489f105d85e07` | MATCH |
| Qq | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` | MATCH |
| batteries | `66e469188fe07963e5cf666c7d4433f45b8131c5` | MATCH |
| Cli | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` | MATCH |

## Fresh builds: commands and exit codes

Before each replay, the four named modules' `.olean`/`.ilean` outputs were removed from the replay output directory and beside the source. The dossier initially had none, and this worktree had no `.lake` build state. The source directory was not in `LEAN_PATH`; only the newly generated module directory and the pinned cached dependency directories were used. No Mathlib build was launched.

Three passes were recorded. The initial two used separate fresh `/tmp` output directories; the authoritative final replay placed its outputs on the worktree's disk volume, where the disk-floor guard was applied before every module. `/tmp` is a separate 32 GiB RAM-backed filesystem; it was not counted as SSD free space. Source/cache and final build output volume had approximately 1.493 TB available throughout, far above 100 GB. Logs and temporary audit source remain under `/tmp/math-verify-332/`. Generated worktree build intermediates were removed after the audit.

| Module | Strict initial pass | Ordinary initial pass | Ordinary final disk-volume pass |
|---|---:|---:|---:|
| HaarClassElevenWord | 0 | 0 | 0 |
| HaarClassElevenClosure | 1 | 0 | 0 |
| HaarClassElevenGraph | 1 | 0 | 0 |
| HaarClassEleven | 1 | 0 | 0 |

Strict output directory: `/tmp/math-verify-332/build435`, flag `-DwarningAsError=true`.
Ordinary initial output directory: `/tmp/math-verify-332/build435-warnings`, flag `-DwarningAsError=false`.
Ordinary final output directory: `<worktree>/.verify-332-build`, flag `-DwarningAsError=false`.
The strict final module failed because the strict Closure output had not been emitted, not because its proof statement failed.

The exact final build script was:

```bash
#!/usr/bin/env bash
set -u
cd /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332
root="$PWD/research/dossiers/haar-class-eleven-girth"
out=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/.verify-332-build
lean=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
cache=/home/derekblair/projects/math/math-proofs/lean/.lake/packages
export LEAN_PATH="$out:$(find -L "$cache" -maxdepth 6 -type d -path '*/.lake/build/lib/lean' | sort | paste -s -d ':' -)"
printf 'LEAN_PATH=%s\n' "$LEAN_PATH"
# Remove stale outputs for these four modules only before the fresh replay.
for mod in HaarClassElevenWord HaarClassElevenClosure HaarClassElevenGraph HaarClassEleven; do
  rm -f -- "$out/$mod.olean" "$out/$mod.ilean" "$root/$mod.olean" "$root/$mod.ilean"
done
for mod in HaarClassElevenWord HaarClassElevenClosure HaarClassElevenGraph HaarClassEleven; do
  free=$(df --output=avail -B1 "$PWD" | tail -1)
  if ((free < 110000000000)); then printf 'DISK FLOOR STOP: %s bytes\n' "$free"; exit 90; fi
  printf '\nCOMMAND: %q --trust=0 -DwarningAsError=false --root=%q -o %q %q\n' "$lean" "$root" "$out/$mod.olean" "$root/$mod.lean"
  "$lean" --trust=0 -DwarningAsError=false --root="$root" -o "$out/$mod.olean" "$root/$mod.lean" > "/tmp/math-verify-332/logs/$mod-435-final.log" 2>&1
  rc=$?
  cat "/tmp/math-verify-332/logs/$mod-435-final.log"
  printf 'EXIT %s %s\n' "$mod" "$rc"
done
```

Executed as:

```bash
bash /tmp/math-verify-332/build435.sh > /tmp/math-verify-332/logs/build435.log 2>&1
bash /tmp/math-verify-332/build435-warnings.sh > /tmp/math-verify-332/logs/build435-warnings.log 2>&1
bash /tmp/math-verify-332/build435-final.sh > /tmp/math-verify-332/logs/build435-final.log 2>&1
```

Each wrapper exited 0 because it deliberately continued through all four module attempts and printed per-module statuses; the table above and the `EXIT` records, rather than wrapper status, determine build success. The first script differs from the displayed final script only in output directory, diagnostic log suffix (`-435.log`), and warning-as-error flag. The second differs only in output directory and diagnostic log suffix (`-435-warnings.log`).

Full final replay output (including retained lint warnings):

```text
LEAN_PATH=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/.verify-332-build:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/proofwidgets/.lake/build/lib/lean

COMMAND: /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=false --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/.verify-332-build/HaarClassElevenWord.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/HaarClassElevenWord.lean
EXIT HaarClassElevenWord 0

COMMAND: /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=false --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/.verify-332-build/HaarClassElevenClosure.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/HaarClassElevenClosure.lean
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/HaarClassElevenClosure.lean:65:60: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/HaarClassElevenClosure.lean:69:56: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/HaarClassElevenClosure.lean:73:65: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'HaarClassElevenClosure.p_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenClosure.q_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenClosure.delt_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenClosure.closes' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT HaarClassElevenClosure 0

COMMAND: /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=false --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/.verify-332-build/HaarClassElevenGraph.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/HaarClassElevenGraph.lean
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/HaarClassElevenGraph.lean:88:45: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'HaarClassElevenGraph.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT HaarClassElevenGraph 0

COMMAND: /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -DwarningAsError=false --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/.verify-332-build/HaarClassEleven.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/HaarClassEleven.lean
'HaarClassEleven.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT HaarClassEleven 0
```

Strict-run diagnostics were the same four unused-tactic locations, promoted to errors:

- `HaarClassElevenClosure.lean:65:60`
- `HaarClassElevenClosure.lean:69:56`
- `HaarClassElevenClosure.lean:73:65`
- `HaarClassElevenGraph.lean:88:45`

Diagnostic text: `Unused tactic linter: <;> should be replaced with ; or be removed.` The subsequent strict assembly attempt reported `HaarClassEleven.lean:1:0: error: unknown module prefix 'HaarClassElevenClosure'`. This limitation is disclosed in the paper. No source changes were made to silence it.

## Forbidden constructs and build warnings

Executed from the worktree root:

```bash
rg -n -w 'sorry|admit|native_decide|axiom' research/dossiers/haar-class-eleven-girth --glob '*.lean'
rg -n 'sorry|admit|native_decide|sorryAx|declaration uses' /tmp/math-verify-332/logs/HaarClassEleven*-435-final.log /tmp/math-verify-332/logs/axioms435-final.log
```

Both commands exited **1**, the ripgrep result for **zero matches**, with empty output. Counts: `sorry=0`, `admit=0`, `native_decide=0`, `axiom declarations=0`, proof-hole warnings=0. The four warnings in the successful builds are exclusively the unused-tactic warnings listed above. `#print axioms` commands are audits, not axiom declarations. Ordinary `decide` is used for finite kernel computation.

## Full axiom audit

All 21 public theorems were audited, not merely the six already printed by the dossier. The private bracket-membership helper is covered transitively by the exported theorems that use it.

Exact temporary audit source `/tmp/math-verify-332/Audit.lean`:

```lean
import HaarClassEleven

#print axioms HaarClassElevenWord.w_len
#print axioms HaarClassElevenClosure.bracket_le
#print axioms HaarClassElevenClosure.q_id
#print axioms HaarClassElevenClosure.p_id
#print axioms HaarClassElevenClosure.w_id
#print axioms HaarClassElevenClosure.q_layer
#print axioms HaarClassElevenClosure.p_layer
#print axioms HaarClassElevenClosure.delt_layer
#print axioms HaarClassElevenClosure.closes
#print axioms HaarClassElevenGraph.extract
#print axioms HaarClassElevenGraph.path_end
#print axioms HaarClassElevenGraph.good_adj
#print axioms HaarClassElevenGraph.port_inj
#print axioms HaarClassElevenGraph.normalized
#print axioms HaarClassElevenGraph.unnormalize_inj
#print axioms HaarClassElevenGraph.adj_map
#print axioms HaarClassElevenGraph.map_cycle
#print axioms HaarClassElevenGraph.as_three
#print axioms HaarClassElevenGraph.any_ports
#print axioms HaarClassEleven.eval_eq
#print axioms HaarClassEleven.any_ports
```

Exact audit script, run with `bash /tmp/math-verify-332/audit-final.sh` (exit **0**):

```bash
#!/usr/bin/env bash
set -u
cd /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332
out=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/.verify-332-build
lean=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
cache=/home/derekblair/projects/math/math-proofs/lean/.lake/packages
export LEAN_PATH="$out:$(find -L "$cache" -maxdepth 6 -type d -path '*/.lake/build/lib/lean' | sort | paste -s -d ':' -)"
"$lean" --trust=0 -DwarningAsError=true /tmp/math-verify-332/Audit.lean > /tmp/math-verify-332/logs/axioms435-final.log 2>&1
rc=$?
cat /tmp/math-verify-332/logs/axioms435-final.log
printf 'EXIT axiom-audit %s\n' "$rc"
exit "$rc"
```

Full output:

```text
'HaarClassElevenWord.w_len' depends on axioms: [propext]
'HaarClassElevenClosure.bracket_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenClosure.q_id' depends on axioms: [propext, Quot.sound]
'HaarClassElevenClosure.p_id' depends on axioms: [propext, Quot.sound]
'HaarClassElevenClosure.w_id' depends on axioms: [propext, Quot.sound]
'HaarClassElevenClosure.q_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenClosure.p_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenClosure.delt_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenClosure.closes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenGraph.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenGraph.path_end' depends on axioms: [propext, Quot.sound]
'HaarClassElevenGraph.good_adj' depends on axioms: [propext, Quot.sound]
'HaarClassElevenGraph.port_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenGraph.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassElevenGraph.unnormalize_inj' does not depend on any axioms
'HaarClassElevenGraph.adj_map' depends on axioms: [propext]
'HaarClassElevenGraph.map_cycle' depends on axioms: [propext]
'HaarClassElevenGraph.as_three' depends on axioms: [propext]
'HaarClassElevenGraph.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
'HaarClassEleven.eval_eq' depends on axioms: [propext]
'HaarClassEleven.any_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT axiom-audit 0
```

The identical audit on the initial ordinary-build directory also exited 0. No `sorryAx`, compiler-backed decision axiom, custom axiom, or other nonstandard dependency occurred.

## Statement fidelity

Source inspection and a separate independent source audit agreed:

1. `adj` (`HaarClassElevenGraph.lean:133`) has vertices `Bool × G` and undirected edges `(false,g)`--`(true,g*p)` for `p` in `{r,s,t}`. Distinct ports and cancellation give three distinct neighbors at every vertex; opposite Boolean layers exclude loops. This is the intended cubic bipartite Haar graph.
2. `HasPortCycle` (`HaarClassElevenGraph.lean:160`) requires an injective map `Fin k → Bool × G` and adjacency from each vertex to its cyclic successor. The theorem's explicit `4 ≤ k` prevents the empty-domain vacuity possible for the predicate at `k=0`. This encodes a genuine simple cycle, not merely a closed walk. The result is stated through this custom predicate, rather than Mathlib's `SimpleGraph.girth`; it directly implies the ordinary girth bound.
3. The final theorem requires only class at most eleven and pairwise port distinctness. These are consistent, nontrivial hypotheses (for example, an abelian group with three distinct elements satisfies them). Closure is derived, not smuggled in as a final hypothesis.
4. Normalizing to `1, s*r⁻¹, t*r⁻¹`, then right-multiplying the true-layer coordinate by `r`, correctly restores the original ports. The transport is injective.
5. The README and Lean P/Q/W literals match exactly, with lengths 26/22/78. All cyclic neighboring labels of W differ. The kernel verifies the length, closure, and no-immediate-return properties used in the proof. The external C++ search and Magnus replay are not needed for the theorem and were not rerun as proof evidence.
6. The lower-central proof yields P,Q in gamma_5, D=P⁻¹Q=[H⁻¹,Q⁻¹] in gamma_7, and W conjugate to [P,D] in gamma_12. A shortest positive repeated-vertex interval in the resulting closed walk is injective; parity and the no-bounce property give even length at least 4.

No weakening or scope inflation was found. Minor metadata drift remains: the README's source-provenance description names earlier class-eight/class-nine certificates collectively, while the Graph module header names class-seven tools and Closure names class-eight. This does not change any theorem or proof.

## Paper and rendering

- Source: `research/dossiers/haar-class-eleven-girth/paper.tex`.
- PDF: `research/dossiers/haar-class-eleven-girth/paper.pdf`.
- Absolute PDF: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/paper.pdf`.
- Pages: **6**.
- File size: **73514 bytes**.
- SHA-256: `e259e848a37cdc7441f46dab7dc58a1b66d2f932d82924c5e8d106654a2578dc`.

The paper names Derek Blair as author and includes the exact theorem and scope, explicit word certificate, faithful proof outline, Lean build/axiom findings and the warning-as-error limitation, and the three references cited by the dossier. Bibliographic metadata was checked against publisher/DBLP/arXiv pages. The paper makes no priority assertion and does not present the README's comparison value 288 as independently verified.

Installed TeX used: `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`, version 0.17.0. The capability's older `~/.local/bin/tectonic` symlink is broken; the existing bundled binary and cache were sufficient. `--only-cached` prevented resource downloads. No installation was performed.

Exact paper commands and outcomes:

```text
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs research/dossiers/haar-class-eleven-girth/paper.tex
Initial draft: exit 1 (uncached lmroman17-regular OTF font).
OT1 Computer Modern attempt: exit 1 (uncached cmr17.tfm).
T1 + cached lmodern attempt: exit 0; one overfull line corrected.
Final manuscript after line-wrap and literal CLI-hyphen corrections: exit 0.

No resources downloaded. Fontconfig emitted host configuration warnings; no final TeX overfull/underfull boxes, undefined references, or missing-glyph diagnostics. Generated paper.log moved into /tmp/math-verify-332/logs/.

pdftoppm -r 110 -png research/dossiers/haar-class-eleven-girth/paper.pdf /tmp/math-verify-332/render/page
exit 0; all six pages rendered and visually inspected.

pdftotext -layout research/dossiers/haar-class-eleven-girth/paper.pdf /tmp/math-verify-332/paper.txt
exit 0; author, exact theorem, scope, word certificate, axioms, command flags, and references checked.

pdfinfo /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/paper.pdf
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 12:26:28 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           6
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       73514 bytes
Optimized:       no
PDF version:     1.5
exit 0

stat -c '%s bytes' /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/paper.pdf
73514 bytes
exit 0

sha256sum /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/paper.pdf
e259e848a37cdc7441f46dab7dc58a1b66d2f932d82924c5e8d106654a2578dc  /home/derekblair/projects/math/math-proofs/worktrees/math-verify-332/research/dossiers/haar-class-eleven-girth/paper.pdf
exit 0

rg -n 'Overfull|Underfull|undefined|Missing character' /tmp/math-verify-332/logs/paper-tex-final.log
exit 1
```

Every final PDF page was rendered with Poppler and visually inspected for clipping, overlaps, missing glyphs, and legibility. Text extraction was checked against the theorem, author, scope, verification result and references. The PDF is not a placeholder.

## Changed files and preservation

New, uncommitted deliverables only:

- `research/dossiers/haar-class-eleven-girth/paper.tex`
- `research/dossiers/haar-class-eleven-girth/paper.pdf`
- `research/dossiers/haar-class-eleven-girth/VERIFY-332.md`

The pre-existing untracked `BRIEF.md` and `launch-codex-lane.sh` were preserved. No existing tracked source, README, replay script, pin, or recorded log was changed. All new logs/audit helpers are in `/tmp/math-verify-332/`; generated worktree build intermediates were removed after verification. No changes were committed.

Unchanged Lean source hashes:

| File | SHA-256 |
|---|---|
| `HaarClassEleven.lean` | `479b6afb4433a7f04f0c3c95aef794699965f5ee70b0273dfcf0f0a18c0b0017` |
| `HaarClassElevenClosure.lean` | `bb8659a1ff0540a8fc83138a68c91a52f368541d0255a375ece5ef0bc47cad9b` |
| `HaarClassElevenGraph.lean` | `0911079f413c58a203f22b09506e39882290e195a81621dd6a9081237142cba1` |
| `HaarClassElevenWord.lean` | `c418f1ab0aa72a42bcfcc381956c1b8f534ed98c201b2e4292a8b1bf4c66d024` |

Verification date: 2026-12-09 UTC.
