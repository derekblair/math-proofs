# PR #165 verification

## Tenth formalization pass

**PASS · 15 December 2026. The pencil exclusion is unconditional in Lean. No proof obligations remain for PR #165.** The [ninth pass](preprints/tomar-pencil/verification/history.md#ninth-formalization-pass) already proved `no_pencil` at `6bee39a3f3a82beee6213c6a197c863974a1b533`. The two finite tests, `Uniform.signs` and `Uniform.endings`, are kernel theorems. The earlier lists of outstanding obligations describe historical revisions only.

This pass proves the [page-one statement](preprints/tomar-pencil/paper.pdf#page=1) directly in a finite projective plane. It also proves [Theorem 2](preprints/tomar-pencil/paper.pdf#page=36) on the number of closed planes. See the [theorem map](lean/docs/tomar-pencil.md) for the dependency chain.

### Statement check

The [audit](lean/TomarPencilAudit.lean) now type-checks both formulations, including a version with the geometric predicates expanded. The original [record](lean/MathProofs/TomarPencil/Profile.lean) and [headline theorem](lean/MathProofs/TomarPencil/GridCoverage.lean) are unchanged.

```lean
theorem no_pencil {P L : Type*} [DecidableEq P] [DecidableEq L]
    {A : Arc P L} : IsEmpty (Pencil A)
```

* [ProjectiveArc](lean/MathProofs/TomarPencil/ProjectiveArc.lean) starts with Mathlib’s finite projective plane of order twelve. From the zero-or-four line condition and an arc point it obtains 40 points and constructs the secant structure. An incidence embedding of an order-three plane gives 13 points and four points on each join, hence pair closure inside the arc.
* [PencilLines](lean/MathProofs/TomarPencil/PencilLines.lean) proves both directions of the comparison with six distinct intersections. An outside centre is impossible because only one line of each subplane extends through it. A point in three planes away from the centre would force two intersection lines to coincide. These arguments import only the geometry through `Profile`.
* [PencilExclusion](lean/MathProofs/TomarPencil/PencilExclusion.lean) proves `no_six_lines` and `no_projective_pencil`. The latter takes four such point sets inside the arc whose six intersections are distinct secant blocks with concurrent ambient extensions. No assumption of a classification, a line bound, an external computation or membership of the centre is needed.

### Further consequences

[AlignedExclusion](lean/MathProofs/TomarPencil/AlignedExclusion.lean) discharges the earlier seven-anchor, clique, packing and parallel formulations with `uniformSeven`, `cliqueCases`, `packingCases` and `parallelCases`. A skeleton avoiding rejection is regular. Hence an aligned triplet precludes any extension. An axis is a line shared by at least three closed planes. Two distinct axes meeting on the arc would give such a triplet in an actual extension, proving `Axis.disjoint`.

[PlaneBound](lean/MathProofs/TomarPencil/PlaneBound.lean) proves `Arc.eight_planes` for any finite family of distinct closed planes. On an axis, four planes cover the arc and at most one other plane meets each of the four axis points. In the absence of an axis, `Arc.six_of_cap` gives an upper bound of six. The unrestricted line bound, the all-triangle profile and existence of a plane of order twelve are separate questions outside the pencil theorem.

### Local verification

* Master was already included at `8f73672eb43ffd53f57d53417920a7250333fcf0`. Both shared files retain all master entries and the Tomar entries. Lean source commit `54ae01af2d25301c9584aa20e7110f3da57c5eec`, paper and theorem map `3eeec64173567dee50c5c3df5b6ab06c6b31b825`.
* Verified all nine cached dependency revisions against the manifest. Elan selected Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Used a separate source copy, empty family output, the exclusive `/tmp/math-lean-build.lock` and a 100 GiB floor. Minimum free space at module start was 1,631,730,790,400 bytes.
* **320 of 320 modules** built in import order with `lean --trust=0 -s 65536 -DwarningAsError=true -R . -o …`. Build and audit ran from 18:08:52 to 18:17:45 PST. Kernel replay with `leanchecker --fresh -v MathProofs.TomarPencil` passed at 18:38:04 PST. Compared source bytes and the source, compilation, object and audit module sets.
* **8,279 declarations, 5,659 theorems, 177 explicit axiom queries.** Scanned every declaration including private ones. The family and both headline theorems use only `propext`, `Classical.choice` and `Quot.sound`. Development and fresh audit transcripts match byte for byte. The family, umbrella, audit and all added Lean lines under `lean/` contain zero whole-word `sorry`, `admit`, `native_decide`, `unsafe` or `axiom` tokens.
* A broader scan of all added `.lean` files relative to master finds one older `native_decide` in the separate [polar partition experiment](research/tomar-three-orbit-obstruction/external-completion/polar-one-partition/PolarLRAT.lean). This [Lean 4.27 research record](research/tomar-three-orbit-obstruction/external-completion/polar-one-partition/README.md) is unchanged from the incoming branch and retains its recorded checksum. It is outside the build and import graph. Neither the experiment nor its LRAT check supplies any proof input here.
* Two [cached, untrusted Tectonic builds](preprints/tomar-pencil/README.md#reproduce-the-pdf) at `SOURCE_DATE_EPOCH=1797336000` match the committed **36-page PDF** byte for byte. All 17 fonts are embedded. Inspected pages 1 and 36. The rendered pages 2–35 and their extracted text match the previous PDF. PDF SHA-256 `7377937112b5c88a5d332a92af091a714d85e29cfda6fb70a4877e225c1153fb`. TeX SHA-256 `7e0a98ce0626a1a5fa8ea8676581da760514283522e8494d20daf1379732c07f`.
* The changes from the incoming head pass `git diff --check`. Full-branch whitespace diagnostics match the incoming historical research files. No fetched scripts or hooks ran. Verification used the local build and replay, without monitoring GitHub Actions.
