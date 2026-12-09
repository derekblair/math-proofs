# PR #324: proof and paper verification

Date: 2026-12-09. Source head:
`92b77730ff024f414d008aaec005c251de367bad`.

**Lean proof verified; paper PDF built and checked in this worktree.**
This follows Derek's 2026-12-09 instruction: no math PR review gate.
The earlier `REVIEW-324.md` is a historical record, not a merge prerequisite.
No further crossed review was performed for this task.

| Required item | Result |
| --- | --- |
| Fresh proof build | 2 modules compiled into a new isolated output directory; both exit 0; zero warnings |
| Zero `sorry` | 0 in each of the two proof files |
| Standard axioms only | All 41 public theorem reports contain only subsets of `propext`, `Classical.choice`, `Quot.sound` |
| Paper PDF | Built successfully; 3 pages; 174,442 bytes; text extraction and visual inspection completed |

## Paper PDF and handoff

PDF: [research/poset-ideal-prefix-capstone/paper.pdf](research/poset-ideal-prefix-capstone/paper.pdf)

Absolute path:
`/home/derekblair/projects/math/math-proofs/worktrees/math-review-324/research/poset-ideal-prefix-capstone/paper.pdf`

Editable/build source:
[research/poset-ideal-prefix-capstone/paper.html](research/poset-ideal-prefix-capstone/paper.html).

**The PDF was absent from the pinned PR commit.** Searching the worktree's
27 tracked TeX sources and 27 tracked PDFs found no matching manuscript.
The PR's three added files were its Lean module, README, and replay script.
I therefore wrote and built a short paper from this capstone's documented
theorem and proof. It covers the ideal-prefix lemma, product bijection,
weighted extension count, degree-bound counterexample, Lean theorem map,
and exact scope. It makes no novelty or broader conjecture claim.

**The new PDF and HTML source are currently untracked worktree artifacts,
not yet part of the remote PR. Bossman must include these two files when
preparing the merge.** I did not commit, push, merge, or comment on GitHub.
The proof head and all previously tracked files remain unchanged.

PDF SHA-256:
`5f45578d18cd7f8c0983f4bb17d55d441366b05a8c4f19cf5f9f02a1c4d08602`

HTML SHA-256:
`664f4997436c4e306efe518f7f5c05899cf8c342dfb5567eedac037ed807f136`

## Fresh Lean build

`git rev-parse HEAD` returned the required head before and after verification
(exit 0). The exact pins are:

- `lean/lean-toolchain`: `leanprover/lean4:v4.35.0`.
- Compiler: Lean 4.35.0, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`, matching both
  `lean/lakefile.lean` and `lean/lake-manifest.json`.
- All nine cached package HEADs match the manifest revisions. No package
  download, installation, shared-cache modification, or chmod was needed.

The new directory `verify-324-evidence/build/` contained **zero** oleans
before compilation. The compiler was invoked directly in dependency order,
with `LEAN_PATH` pointing only to this new output directory, so the capstone
imports the freshly compiled dependency rather than an earlier worktree
artifact. The dependency itself imports `Std`.

The exact commands and child environment are recorded in
[proof-results.json](verify-324-evidence/proof-results.json).
Equivalent commands from this worktree root are:

```sh
verify_root="$PWD"
verify_tc=/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0
export LEAN_SYSROOT="$verify_tc"
export LEAN_PATH="$verify_root/verify-324-evidence/build"
export ELAN_AUTO_INSTALL=0

"$verify_tc/bin/lean" --root="$verify_root/lean" \
  -o "$verify_root/verify-324-evidence/build/MathProofs/PosetCoupledSuffix.olean" \
  "$verify_root/lean/MathProofs/PosetCoupledSuffix.lean"

"$verify_tc/bin/lean" --root="$verify_root/lean" \
  -o "$verify_root/verify-324-evidence/build/MathProofs/PosetIdealPrefix.olean" \
  "$verify_root/lean/MathProofs/PosetIdealPrefix.lean"
```

Both compiler commands exited **0**. Exactly **2 project proof modules**
were freshly compiled, with **0 warnings** and **0 third-party module
builds**. Logs:
[PosetCoupledSuffix](verify-324-evidence/build-PosetCoupledSuffix.log),
[PosetIdealPrefix](verify-324-evidence/build-PosetIdealPrefix.log).

## Placeholder and axiom checks

For each proof file, `rg -n` checked the exact regexes `\bsorry\b`,
`\badmit\b`, `\bnative_decide\b`, and `\baxiom\b`.
Every scan exited **1**, meaning no matches, not an execution error.

| Proof file | sorry | admit | native_decide | custom axiom declaration markers |
| --- | ---: | ---: | ---: | ---: |
| `lean/MathProofs/PosetCoupledSuffix.lean` | 0 | 0 | 0 | 0 |
| `lean/MathProofs/PosetIdealPrefix.lean` | 0 | 0 | 0 | 0 |

The fresh-build audit file
[AxiomAudit.lean](verify-324-evidence/AxiomAudit.lean) imports the freshly
built capstone and executes `#print axioms` on every public theorem:
**25 capstone + 16 dependency = 41**. With the same environment above:

```sh
"$verify_tc/bin/lean" "$verify_root/verify-324-evidence/AxiomAudit.lean"
```

**Exit 0. All 41 reports are standard-only; zero nonstandard axioms.**
Complete output: [axioms.log](verify-324-evidence/axioms.log).
The 11 capstone headline outputs are reproduced verbatim:

```text
'Peter.IdealPrefix.selected_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.IdealPrefix.first_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.IdealPrefix.product_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.IdealPrefix.roster_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.IdealPrefix.roster_statistic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.IdealPrefix.exterior_unique' depends on axioms: [propext, Quot.sound]
'Peter.IdealPrefix.partition_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.IdealPrefix.final_weighted_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.IdealPrefix.observed_ideal' depends on axioms: [propext, Quot.sound]
'Peter.IdealPrefix.observed_type_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Peter.IdealPrefix.full_enumerated_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The scan scope is the two actual proof files. The old review's separate
Comparator challenge is neither imported nor included in this build.

## PDF build and validation

The declared `~/.local/bin/tectonic` link is broken. An existing runtime
copy of Tectonic 0.17.0 was located and tried offline with `--only-cached`.
The attempts exited 1 because the cached Latin Modern and then Computer
Modern title fonts were missing. No TeX resources were installed or
downloaded. The attempted LaTeX source and logs are retained under
`verify-324-evidence/paper-latex-attempt.*`, `pdf-build.log`, and
`pdf-build-cm.log`; they are not the final PDF build source.

The final PDF was built from `paper.html` using installed
`Chromium 158.0.8127.107 Omarchy`, local fonts, and a separate task-only
browser profile. The document has no external assets or scripts.
From the worktree root, the successful command was:

```sh
/usr/bin/chromium --headless --no-pdf-header-footer --disable-gpu \
  --disable-background-networking --disable-component-update --no-first-run \
  --user-data-dir="$PWD/verify-324-evidence/pdf-browser-profile" \
  --print-to-pdf="$PWD/research/poset-ideal-prefix-capstone/paper.pdf" \
  "file://$PWD/research/poset-ideal-prefix-capstone/paper.html"
```

**Exit 0.** Fully expanded command and result:
[pdf-build-command.json](verify-324-evidence/pdf-build-command.json).
Final build log:
[pdf-build-chromium-final.log](verify-324-evidence/pdf-build-chromium-final.log).
The printing flags follow the
[official Chromium headless printing reference](https://developer.chrome.com/docs/automation-and-testing/headless-cli).

Validation commands, each **exit 0**:

```sh
pdfinfo research/poset-ideal-prefix-capstone/paper.pdf
pdftotext -layout research/poset-ideal-prefix-capstone/paper.pdf verify-324-evidence/paper-text.txt
pdftoppm -scale-to 1400 -png research/poset-ideal-prefix-capstone/paper.pdf verify-324-evidence/pdf-render/deliverable-page
```

`pdfinfo` confirms **3 US Letter pages**, **174,442 bytes**, a tagged PDF,
and no encryption or JavaScript. All three final rendered pages were
visually inspected: formulas, subscripts, theorem table, text and page
numbers are legible; no clipping, missing glyphs, overflow, or blank page
remains. Receipts: [pdfinfo.txt](verify-324-evidence/pdfinfo.txt),
[extracted text](verify-324-evidence/paper-text.txt), and
[page renders](verify-324-evidence/pdf-render/).

Machine-readable summary and artifact hashes:
[verification-result.json](verify-324-evidence/verification-result.json).
Final recorded free space on `/home`: **1,494,727,913,472 bytes**, above the
100 GB floor. No proof source, tracked file, Git index, shared Lean cache,
or other tmux session was changed.
