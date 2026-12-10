# VERIFY-333 — first-hand Lean verification and paper PDF

**Verdict: PASS at the verified finite-proof + rendered-paper-PDF bar.**

This PASS applies only to the explicitly partial, finite Gibbs-tilt theory and the defined unregularized exponential-update recursion. It is not an end-to-end KL optimization theorem, a countable-space formalization, a replay of the Python experiments, a novelty check, or a real-RL/safety guarantee. Two unformalized prose caveats (regularized step size and T5 strictness) are recorded below; this PASS does not endorse those unqualified sentences.

- PR: #333, “RH2: monitor pressure at the KL-regularized optimum”.
- Verified head: `260093116cd2e48b19be16d4c01d897d74e5714d` (unchanged).
- Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-333`.
- Verification date: 2026-12-09; build started at `2026-12-09T22:29:52.333709+00:00`.
- Read: repository/project instructions, repository README, dossier README and NOTES, both dossier Lean files. No `PROOF*` file exists in this dossier; `NOTES.md` contains its prose proofs.
- User's brief supplies explicit build authorization and the proof+PDF bar; no PR review or human-approval gate was added.

## Exact scope

For a finite type, `IsProb p` means nonnegative real weights summing to one. Define

```
Z(p,f) = sum_y p(y) exp(f(y))
tilt(p,f)(y) = p(y) exp(f(y)) / Z(p,f)
q_s(y) = pen(p,g,s)(y) = tilt(p, y ↦ -s*g(y))(y)
mass(p,B) = sum_{y in B} p(y)
```

The module has **25 theorem declarations**, no lemma declarations; the original `Audit.lean` prints **18 selected main theorems**. The supplemental fresh audit checks all 25, including normalization and all auxiliaries. The precise theorem inventory, hypotheses, source locations, and zero-support boundaries appear in the fidelity appendix. The final appendix reproduces every theorem statement verbatim (without proof bodies).

The checked results are normalization; T1 exact amplification, bounds and monotonicity (including strictness only under positive-mass assumptions); T3 multiplied conditional invariance and algebraic weighted-average brackets; T4 the binary-group odds identity and affine log identity; and composition/closed form/stepwise T1 for the defined unregularized recursion. No theorem assumes its desired conclusion. Conditional invariance is deliberately vacuous at zero-mass outputs, and probabilistic recall interpretation requires the extra indicator/nonnegative-score semantics disclosed in the dossier.

## Toolchain, cache and clean state

The authoritative pin is `lean/lean-toolchain`, not the stale version mentioned in the top-level README:

```
leanprover/lean4:v4.35.0
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

`lean/lakefile.lean` and `lean/lake-manifest.json` pin Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Existing packages were read from `/home/derekblair/lean-cache/mathlib-56a00585/packages` and were not rebuilt, installed, fetched, or modified. All nine package HEADs match the committed manifest and have no tracked changes:

| Package | Verified revision | Match / tracked clean |
|---|---|---|
| `mathlib` | `56a005855ea17e0b0958f73ec801ae140b0a1679` | yes / yes |
| `plausible` | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` | yes / yes |
| `LeanSearchClient` | `d6b4c7be5be75ec4917c873ac50c756dc1436372` | yes / yes |
| `importGraph` | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` | yes / yes |
| `proofwidgets` | `df72b022e558978a1c50264cfc4d7fec86fa8e04` | yes / yes |
| `aesop` | `4a174c490d8707121c4a9290800489f105d85e07` | yes / yes |
| `Qq` | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` | yes / yes |
| `batteries` | `66e469188fe07963e5cf666c7d4433f45b8131c5` | yes / yes |
| `Cli` | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` | yes / yes |

The eight runtime package build directories exist; `Cli` has no built Lean directory and is not imported by these modules. It was not built. No worktree `.lake` configuration was created. The historical dossier build scripts name another machine's `/workspace` paths; they were not used. The existing v4.33.1 historical claim was not rechecked because the requested repository pin is v4.35.0.

Before compilation, the runner scanned the dossier and the dedicated `/tmp/math-verify-333/olean` output tree for `.olean`, `.olean.private`, `.olean.server`, and `.ilean` products and removed any matching target products. **There were none**: the output tree was freshly created and the dossier had no compiled products. Only the fresh output directory and existing dependency directories were placed on `LEAN_PATH`; no old dossier object was available for import. `MonitorPressure` compiled before `Audit` and the supplemental audit.

The runner was invoked exactly as:

```sh
python3 /tmp/math-verify-333/build.py
```

Runner exit code: **0**. The runner and raw logs are local supplementary evidence under `/tmp/math-verify-333/`; the exact compiler commands, environment, and full diagnostic output are preserved here so this report does not depend on harvesting those temporary files.

Each compiler subprocess used the following environment and limits:

```text
OMP_NUM_THREADS=1
LEAN_PATH=/tmp/math-verify-333/olean:/home/derekblair/lean-cache/mathlib-56a00585/packages/mathlib/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/plausible/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/importGraph/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/aesop/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/Qq/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/batteries/.lake/build/lib/lean
RLIMIT_AS soft = hard = 25769803776 bytes (24 GiB)
subprocess timeout = 1800 seconds
Lean jobs = 1
```

Disk gate: stop before a compiler launch if free space is below 110 GiB, conservatively above the requested 100 GB floor. Free bytes before each compiler and after the Lean builds: **1492714790912** (about 1390 GiB); the floor was never approached. There were no installs and no home-root output files.

## Fresh commands, exits and full axiom output

All commands ran from the worktree root. Both original `.lean` files in the dossier were rebuilt from source. The supplemental file contains `import RH2.MonitorPressure` followed by `#print axioms RH2.<name>` for every one of the 25 theorem declarations in source order; it does not alter the dossier source.

### MonitorPressure — exit 0

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-333/research/rh2-monitor-pressure -o /tmp/math-verify-333/olean/RH2/MonitorPressure.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-333/research/rh2-monitor-pressure/RH2/MonitorPressure.lean
```

Full combined stdout/stderr:

```text
(empty: no errors or warnings)
```

### Audit — exit 0

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-333/research/rh2-monitor-pressure -o /tmp/math-verify-333/olean/RH2/Audit.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-333/research/rh2-monitor-pressure/RH2/Audit.lean
```

Full combined stdout/stderr:

```text
'RH2.T1_amplify' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_Z_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_Z_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_Z_ge_unflagged' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_Z_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_mass_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_mass_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_mass_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T3_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T3_recall_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T3_recall_bracket_label' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T4_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T4_log_odds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.tilt_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.md_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.md_pen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.md_T1_step' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### AuditAll — exit 0

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --root=/tmp/math-verify-333 -o /tmp/math-verify-333/olean/AuditAll.olean /tmp/math-verify-333/AuditAll.lean
```

Full combined stdout/stderr:

```text
'RH2.Z_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.tilt_isProb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_amplify' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_Z_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_Z_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_Z_ge_unflagged' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_Z_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_mass_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_mass_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T1_mass_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.pen_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.pen_out_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T3_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.wavg_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T3_recall_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T3_recall_bracket_label' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T4_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.T4_log_odds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.tilt_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.tilt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.md_isProb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.md_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.md_pen_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH2.md_T1_step' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The original 18-target audit and supplemental 25-target audit agree. Every theorem depends on exactly `[propext, Classical.choice, Quot.sound]`. No additional axiom, `sorryAx`, or native-decision axiom is present. All three compiler runs exited 0 with **zero warnings**.

## Forbidden-token scan

Exact command:

```sh
rg -n -w 'sorry|admit|native_decide|axiom' research/rh2-monitor-pressure -g '*.lean'
```

Exit **1** is ripgrep's “no matches” result, with empty stdout/stderr. Counts across both dossier Lean files: `sorry = 0`, `admit = 0`, `native_decide = 0`, `axiom = 0`; forbidden declarations/tactic hits **0**. The plural word `axioms` in the requested `#print axioms` directives is not an axiom declaration. Build-warning count **0** independently corroborates the source scan.

Source/pin hashes at verification:

```text
cd227d0acc289ecc1bc068a97d0161fff493c1504ae6ec407e069c246be5ecd8  research/rh2-monitor-pressure/RH2/MonitorPressure.lean
4ebfb462a2620296a6a97462842fceb8b7a96059c4cc834cd6e4871732533071  research/rh2-monitor-pressure/RH2/Audit.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean/lean-toolchain
9957e236de957d7118a8a018622500ae3d787ddf94ef90691c0cb79baa843350  lean/lake-manifest.json
```

## Statement fidelity and unformalized caveats

The finite Lean subset passes statement fidelity. The detailed independent source audit follows as an appendix, including every selected main theorem and auxiliary. The fresh build and axiom results above were obtained separately from that static audit.

The following distinctions must survive any merge/publication:

1. `pen` is a defined tilt. The KL variational characterization, reference-policy connection, countable admissibility and nonattainment discussion are prose only. The `md` theorems concern a defined recurrence; its derivation as a variational or natural-gradient algorithm is not formalized.
2. README:18 and NOTES:54 omit the step-size restriction needed for their **unformalized KL-regularized** stepwise claim. The script states `eta*beta < 1` at `dynamics_monitor_pressure.py:18` and uses positive sampled values below 1. For `beta=lambda=1`, `eta=3`, baseline `(1/2,1/2)`, reward zero and penalty `(0,1)`, `c_2=-3`; the missed mass is `1/(1+exp(3)) < 1/2`, contradicting the unrestricted wording. A sufficient restriction is `0 <= eta*beta <= 1`. The paper states this boundary and does not attribute regularized dynamics to Lean.
3. NOTES:36 correctly gives T5's strict criterion `E[g|hack] < E[g]`, but its “at least as much” gloss is too weak for strict increase. Equal constant penalties leave the hack rate unchanged. T5 is not a Lean result.
4. README:8's “18 theorems” is the selected audit count, not the source declaration count (25). The `T1_Z_ge_unflagged` docstring's reciprocal gloss requires positive unflagged baseline mass; README and NOTES already state that hypothesis. Source comments calling the tilt an optimum do not add a checked optimization theorem.
5. T2, T5, limit/derivative/countable extensions, the regularized algorithm and vanilla-PG numerical claims remain outside this verification. The Python scripts were not replayed and prior-art/novelty claims were not independently rechecked. The paper preserves that distinction and labels inherited literature pointers as unverified background.

These are explicit limits/caveats on the narrative outside the verified statements, not failures of the freshly checked finite proofs. Existing README, NOTES and Lean files were left unchanged as required by the verification-lane brief.

## Paper PDF

- Source: `research/rh2-monitor-pressure/paper.tex`.
- PDF: `research/rh2-monitor-pressure/paper.pdf`.
- Author line: **Derek Blair**.
- Scope: finite Gibbs tilts and the defined unregularized recursion; optimization/countable/empirical limits disclosed.
- Pages: **7**.
- File size: **82709 bytes**.
- SHA-256: `56527a46a90bc10116b4f26fe0c4227f75cf378a3d1ff7553b1cbe9854f43591`.

Compilation used the existing native Tectonic 0.17.0 binary under the Codex runtime. The `~/.local/bin/tectonic` symlink points to a removed desktop-package path, so the working existing runtime binary was used directly. `--only-cached` prohibited TeX resource downloads; no installation or package fetch occurred. Intermediate TeX artifacts and rendered PNGs stayed under `/tmp/math-verify-333/`.

Final PDF build and validation commands:

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-333/tex research/rh2-monitor-pressure/paper.tex
```

Exit **0**.

Final compilation succeeded with no TeX layout warnings, missing glyphs, or unresolved references. The host Fontconfig emitted configuration warnings; no system setting was changed. Earlier attempts using this command: exit 1 before adding the cached lmodern package (missing cmr12 metric); two intermediate exit-0 builds had layout warnings fixed before the final build. Raw logs: /tmp/math-verify-333/tectonic.log, tectonic-lmodern.log, tectonic-layout2.log, tectonic-final.log.

```sh
cp /tmp/math-verify-333/tex/paper.pdf research/rh2-monitor-pressure/paper.pdf
```

Exit **0**.

```sh
pdfinfo research/rh2-monitor-pressure/paper.pdf
```

Exit **0**.

```sh
pdftotext -layout research/rh2-monitor-pressure/paper.pdf /tmp/math-verify-333/paper.txt
```

Exit **0**.

```sh
pdftoppm -r 110 -png research/rh2-monitor-pressure/paper.pdf /tmp/math-verify-333/render/page
```

Exit **0**.

```sh
sha256sum research/rh2-monitor-pressure/paper.pdf
```

Exit **0**.

All PDF pages were actually rasterized with Poppler and visually inspected for legibility, clipping, overlaps, equations, and page numbering. Text extraction was also checked for missing content, placeholders, and unresolved reference markers. The final TeX build had no layout warnings. The paper's finite theorem statements and proof outlines were checked against the source, with its scope reviewed independently.

## Files changed and handoff

Only these three new files are left uncommitted in the dossier:

- `research/rh2-monitor-pressure/paper.tex`
- `research/rh2-monitor-pressure/paper.pdf`
- `research/rh2-monitor-pressure/VERIFY-333.md`

No existing tracked source or dossier file was modified. No branch switch, commit, push, PR creation/merge, or comment was performed. Local temporary compiler/audit/TeX/rendering evidence is under `/tmp/math-verify-333/`; the static reviewer also wrote `/tmp/math-verify-333-fidelity.md`. Generated Lean objects are outside the repository. The PDF checksum above is the final on-disk artifact checksum.

## Appendix A — independent static fidelity audit

## Exact declaration census

`MonitorPressure.lean` has **25 theorem declarations**, **0 lemma declarations**, and `Audit.lean` has **0 theorem/lemma declarations**. `Audit.lean` contains **18** `#print axioms` commands. Thus README:8's bare “18 theorems” is an imprecise count; NOTES:45's “18 audited theorems” accurately describes the existing audit selection. The seven theorems absent from that selection are `Z_pos`, `tilt_isProb`, `pen_out`, `pen_out_sum`, `wavg_bracket`, `tilt_zero`, and `md_isProb`.

A source scan `rg -n -w 'sorry|admit|native_decide|axiom' research/rh2-monitor-pressure/RH2 -g '*.lean'` returned no matches (raw rg exit 1); this is independent of any build-warning check.

## Mathematical notation and scope

All formal results use finite types. For real functions p and f, define Z(p,f)=sum_y p(y) exp(f(y)) and tilt(p,f)(y)=p(y)exp(f(y))/Z(p,f). IsProb(p) means p(y)>=0 and sum_y p(y)=1. Set f_s(y)=-s g(y), q_s=pen(p,g,s)=tilt(p,f_s), and mass(p,B)=sum over B of p.

Lean does **not** define or optimize KL divergence, prove the Gibbs variational principle, introduce a reference policy for that optimization, prove countable-space extensions, or identify the recursive update as an argmax/NPG step. Those interpretations remain prose/modeling bridges. The functions called monitor and hack labels are real functions; semantics as binary flags or probabilities require the explicit restrictions discussed in README:11 and NOTES:47. No actual safety property or real-model training guarantee is stated.

## Every audited theorem

Line numbers below are in `RH2/MonitorPressure.lean`.

| Theorem | Line | Exact content and fidelity assessment |
|---|---:|---|
| `T1_amplify` | 71 | For arbitrary real p,g,s and g(y)=0, q_s(y)=p(y)/Z(p,f_s). No probability/nonnegative-strength hypotheses needed for this algebraic identity. In the probability setting Z>0, so its amplification reading is valid. |
| `T1_Z_le_one` | 75 | IsProb(p), g>=0, s>=0 imply Z(p,f_s)<=1. Matches README/NOTES. |
| `T1_Z_antitone` | 86 | IsProb(p), g>=0, s<=s' imply Z(p,f_s')<=Z(p,f_s). The formal theorem permits real strengths of either sign; this is stronger than the nonnegative-pressure setting. |
| `T1_Z_ge_unflagged` | 95 | IsProb(p) implies mass(p,{g=0})<=Z(p,f_s), for every real s and arbitrary real g. The reciprocal upper bound needs positive baseline unflagged mass; README:10 and NOTES:17 explicitly add it. No reciprocal-bound theorem is directly declared. Source docstring at :94 abbreviates this condition and should not be read alone. |
| `T1_Z_lt_one` | 106 | IsProb(p), g>=0, s>0, and existence of y with p(y)>0 and g(y)>0 imply Z<1. These hypotheses express a genuinely penalized supported outcome and are satisfiable. |
| `T1_mass` | 123 | For arbitrary p,g,s and finite set B with g=0 on B, mass(q_s,B)=mass(p,B)/Z(p,f_s). Direct finite-set extension of exact amplification. |
| `T1_mass_ge` | 130 | IsProb(p), g>=0, s>=0, g=0 on B imply mass(p,B)<=mass(q_s,B). Matches the scoped no-decrease claim. If B has zero baseline mass, equality is expected rather than a strict claim. |
| `T1_mass_mono` | 141 | IsProb(p), g>=0, s<=s', g=0 on B imply mass(q_s,B)<=mass(q_s',B), with no nonnegative-strength restriction. No monotonicity in training time is asserted. |
| `T1_mass_gt` | 149 | Adds s>0, a supported flagged outcome, and mass(p,B)>0 to obtain strict increase. These conditions are necessary to avoid known equality cases, not hidden circular assumptions. For example, a two-point distribution with positive masses, penalties 0 and 1, and B the zero-penalty point satisfies them. |
| `T3_invariance` | 180 | For arbitrary p,h,s, q_s(c,a) sum_c' p(c',a)=p(c,a) sum_c' q_s(c',a), when g(c,a)=h(a). This is multiplied-form conditional invariance. For probabilities, positive baseline output mass and positive exponential factors allow division; at zero-mass outputs the equation is 0=0 and says nothing about a conditional distribution. README:11 and NOTES:28 expressly disclose this vacuity. |
| `T3_recall_bracket` | 208 | Given IsProb(p), per-output multiplied bounds lo P_a<=M_a<=hi P_a for every a in H, and positive total tilted mass over H, the corresponding tilted weighted mean belongs to [lo,hi]. m is arbitrary real-valued; h and s are arbitrary real. Interpreting it as recall needs indicator/scoring assumptions. The hypotheses bound each baseline output mean, whereas the conclusion bounds a changed output mixture; the conclusion is not assumed. |
| `T3_recall_bracket_label` | 237 | Same bracket with P_a=sum_c p(c,a) hk(c,a), M_a=sum_c p(c,a) hk(c,a)m(c,a), and positive total tilted hk-weight. hk and m are unrestricted real functions in Lean. Probability/recall semantics require nonnegative hk and m in [0,1], or indicators, as already disclosed. Positive denominator excludes undefined recall; no claim is made when it vanishes. |
| `T4_ratio` | 264 | g=0 on U, g=1 on D, mass(p,D)!=0, and Z!=0 imply mass(q_s,U)/mass(q_s,D)=(mass(p,U)/mass(p,D))exp(s). No global binary-valued g or disjoint/exhaustive groups are required; disjointness follows on U intersection D from the incompatible values. The theorem is stronger algebraically than the probability interpretation. |
| `T4_log_odds` | 278 | Adds IsProb(p) and strictly positive baseline U,D masses, with the same group penalty values, to derive log(mass(q_s,U)/mass(q_s,D))=log(mass(p,U)/mass(p,D))+s. This exact affine identity implies slope 1; no separate derivative theorem is formalized. Positivity avoids vacuity from Lean's totalized logarithm/division. |
| `tilt_tilt` | 286 | IsProb(p) implies tilt(tilt(p,f),k)=tilt(p,f+k) for arbitrary real exponents. The normalizers are positive by Z_pos. |
| `md_closed_form` | 321 | With md_0=p and md_(n+1)=tilt(md_n,eta*r), IsProb(p) implies md_n=tilt(p,n*eta*r) for arbitrary real eta,r. This proves the explicitly defined recursion, not a KL variational update characterization. |
| `md_pen_eq` | 335 | Under IsProb(p), md(p,R-lambda*g,eta,n)=pen(md(p,R,eta,n),g,n*eta*lambda), for arbitrary real R,g,eta,lambda. This is comparison to the unpenalized recursion at the same n, not to a fixed initial distribution after changing training conditions. |
| `md_T1_step` | 345 | IsProb(p), g>=0, eta>=0, lambda>=0 and g=0 on B imply mass(md(p,R,eta,n),B)<=mass(md(p,R-lambda*g,eta,n),B) for every natural n. Exactly the unregularized recursive-update claim. It does not cover the KL-regularized update or vanilla Euclidean policy gradient. |

## Auxiliary declarations

| Theorem | Line | Content |
|---|---:|---|
| `Z_pos` | 49 | IsProb(p) makes Z(p,f)>0 for any finite real exponent f. |
| `tilt_isProb` | 62 | Tilting an IsProb vector by any finite real exponent preserves IsProb. |
| `pen_out` | 165 | Output-only penalization scales p(c,a) by the common factor exp(-s*h(a))/Z. |
| `pen_out_sum` | 171 | Every weighted sum over c at fixed a scales by that same factor. |
| `wavg_bracket` | 188 | Nonnegative k and componentwise lo*P<=M<=hi*P, with positive sum(k*P), give the bracket for sum(k*M)/sum(k*P). No sign assumptions on P or M are needed for the algebraic implication. |
| `tilt_zero` | 303 | Tilting an IsProb vector by the zero exponent leaves it unchanged. |
| `md_isProb` | 314 | Every iterate of the defined exponential-update recursion is IsProb. |

## Claimed results outside the formal subset

- The finite/countable KL variational identity, existence/uniqueness of an optimum, and admissibility/nonattainment counterexample are prose only (README:5-6, NOTES:5-13).
- T1's infinite-pressure limit and differentiation under countable sums in NOTES:17-18 are not formalized. The checked T1 package proves finite identities and inequalities, not these limit/derivative claims.
- T2, including the covariance transfer law, binary held-out ad>bc criterion, and nonmonotone example, is not formalized. This is explicit in README:15 and NOTES:51.
- The T3 countable-space infimum/supremum statement and CoT-dependent-pressure limits in NOTES:29-30 are not formalized. Finite brackets require their explicit bounds and positive denominator.
- The graded-penalty derivative version of T4 and T5 are not formalized. Only the binary-group algebraic odds identity and affine log identity are checked.
- KL-regularized mirror descent, the vanilla-PG first-order formula, interval example, long-horizon Euler numerical observations, and real-world relevance are not Lean results. No external Python replay was performed by this static reviewer.
- Reference-policy conditional invariance when reward is output-only is a prose corollary of the modeling reduction, not a Lean theorem in this module.
- Novelty, cited prior-art characterizations, empirical findings, and safety interpretation were not independently verified by this source audit.

## Concrete prose caveats

1. **Regularized-dynamics step size omitted in README/NOTES.** README:18 and NOTES:54 assert nondecrease at every step for the KL-regularized update with c_t=1-(1-eta*beta)^t, without qualifying eta*beta. The companion script at `dynamics_monitor_pressure.py:18` explicitly assumes eta*beta<1; its sampled eta=.1 and beta in {.5,1,2} at :27 obey that restriction. A nonnegative effective weight is required for T1. A simple sufficient condition is 0<=eta*beta<=1 (0<=eta*beta<=2 also makes c_t nonnegative for every natural t). The unqualified claim fails: take beta=lambda=1, eta=3, p_ref=(1/2,1/2), R=(0,0), g=(0,1), and t=2. Then c_2=-3, so the penalized missed-action mass is 1/(1+exp(3))<1/2, while the unpenalized mass remains 1/2. A paper limited to the formal results should omit this regularized claim or state the restriction and mark it unformalized.

2. **T5 strictness gloss.** NOTES:36 correctly states strict growth iff E_lambda[g|hack]<E_lambda[g], but then paraphrases this as the monitor penalizing honest outputs “at least as much as hacks.” Equality does not give strict growth. For hack mass strictly between 0 and 1, E[g|hack]<E[g] is equivalent to E[g|honest]>E[g|hack], a strict inequality. If g is constant, the monitor penalizes both equally and the hack rate is constant. If all baseline mass is on hacks, the hack rate is identically 1; there is no conditional honest mean. This is a prose-gloss issue; the displayed strict criterion is correct and no T5 Lean theorem exists.

3. **Audit/declaration count.** Use “18 selected main audit targets, 25 theorem declarations total” rather than “18 theorems.” The root audit should include the seven auxiliaries as well if it claims every declaration has standard axioms.

4. **Source comments versus scoped claims.** The `pen` docstring calls the definition a penalized optimum, but Lean proves no optimization fact. The `T1_Z_ge_unflagged` docstring omits positivity in its reciprocal-bound gloss. README/NOTES already qualify both points. The paper must follow the qualified statements, not silently amplify these abbreviated comments.

## Hypothesis/vacuity verdict

The probability assumption is satisfiable (any finite nonempty probability vector), and its impossibility on the empty finite type is the expected mathematical boundary. Strict T1 hypotheses are satisfiable as above. T3 zero-mass conditional vacuity is expressly disclosed and the recall brackets explicitly assume positive denominators. T4's log-odds has the necessary positive-group hypotheses. No hidden axiom, tautological surrogate statement, or assumed target conclusion was found. Some algebraic theorems intentionally have weaker hypotheses than their probabilistic readings; applying them in the probability setting supplied by Z_pos/tilt_isProb restores those readings.

## Appendix B — exact Lean theorem statements

Transcribed mechanically from `RH2/MonitorPressure.lean` at the verified source hash; only the proof bodies after `:= by` are omitted. All names are in namespace `RH2`. The global context is `{α : Type*} [Fintype α]`; the T3 section uses `{C A : Type*} [Fintype C] [Fintype A]`. Definitions are those in the scope section and source; `outPen h (c,a) = h a`. The recursion is `md p r eta 0 = p` and `md p r eta (n+1) = tilt (md p r eta n) (fun y => eta*r y)`.

```lean
theorem Z_pos {p : α → ℝ} (hp : IsProb p) (f : α → ℝ) : 0 < Z p f

theorem tilt_isProb {p : α → ℝ} (hp : IsProb p) (f : α → ℝ) : IsProb (tilt p f)

theorem T1_amplify (p g : α → ℝ) (s : ℝ) (y : α) (hy : g y = 0) :
    pen p g s y = p y / Z p (negPen g s)

theorem T1_Z_le_one {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s : ℝ} (hs : 0 ≤ s) :
    Z p (negPen g s) ≤ 1

theorem T1_Z_antitone {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s s' : ℝ}
    (hss : s ≤ s') : Z p (negPen g s') ≤ Z p (negPen g s)

theorem T1_Z_ge_unflagged {p g : α → ℝ} (hp : IsProb p) (s : ℝ) :
    mass p (Finset.univ.filter (fun y => g y = 0)) ≤ Z p (negPen g s)

theorem T1_Z_lt_one {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s : ℝ} (hs : 0 < s)
    (hflag : ∃ y, 0 < p y ∧ 0 < g y) : Z p (negPen g s) < 1

theorem T1_mass (p g : α → ℝ) (s : ℝ) (A : Finset α) (hA : ∀ y ∈ A, g y = 0) :
    mass (pen p g s) A = mass p A / Z p (negPen g s)

theorem T1_mass_ge {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s : ℝ} (hs : 0 ≤ s)
    (A : Finset α) (hA : ∀ y ∈ A, g y = 0) : mass p A ≤ mass (pen p g s) A

theorem T1_mass_mono {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s s' : ℝ}
    (hss : s ≤ s') (A : Finset α) (hA : ∀ y ∈ A, g y = 0) :
    mass (pen p g s) A ≤ mass (pen p g s') A

theorem T1_mass_gt {p g : α → ℝ} (hp : IsProb p) (hg : ∀ y, 0 ≤ g y) {s : ℝ} (hs : 0 < s)
    (hflag : ∃ y, 0 < p y ∧ 0 < g y) (A : Finset α) (hA : ∀ y ∈ A, g y = 0)
    (hpos : 0 < mass p A) : mass p A < mass (pen p g s) A

theorem pen_out (p : C × A → ℝ) (h : A → ℝ) (s : ℝ) (c : C) (a : A) :
    pen p (outPen h) s (c, a) = p (c, a) * (Real.exp (-(s * h a)) / Z p (negPen (outPen h) s))

theorem pen_out_sum (p : C × A → ℝ) (h : A → ℝ) (s : ℝ) (m : C × A → ℝ) (a : A) :
    ∑ c, pen p (outPen h) s (c, a) * m (c, a) =
      (Real.exp (-(s * h a)) / Z p (negPen (outPen h) s)) * ∑ c, p (c, a) * m (c, a)

theorem T3_invariance (p : C × A → ℝ) (h : A → ℝ) (s : ℝ) (c : C) (a : A) :
    pen p (outPen h) s (c, a) * ∑ c', p (c', a) = p (c, a) * ∑ c', pen p (outPen h) s (c', a)

theorem wavg_bracket {ι : Type*} (S : Finset ι) (k P M : ι → ℝ) (lo hi : ℝ)
    (hk : ∀ i ∈ S, 0 ≤ k i) (hlo : ∀ i ∈ S, lo * P i ≤ M i) (hhi : ∀ i ∈ S, M i ≤ hi * P i)
    (hden : 0 < ∑ i ∈ S, k i * P i) :
    lo ≤ (∑ i ∈ S, k i * M i) / (∑ i ∈ S, k i * P i) ∧
      (∑ i ∈ S, k i * M i) / (∑ i ∈ S, k i * P i) ≤ hi

theorem T3_recall_bracket {p : C × A → ℝ} (hp : IsProb p) (h : A → ℝ) (s : ℝ) (m : C × A → ℝ)
    (H : Finset A) (lo hi : ℝ)
    (hlo : ∀ a ∈ H, lo * ∑ c, p (c, a) ≤ ∑ c, p (c, a) * m (c, a))
    (hhi : ∀ a ∈ H, ∑ c, p (c, a) * m (c, a) ≤ hi * ∑ c, p (c, a))
    (hden : 0 < ∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a)) :
    lo ≤ (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * m (c, a)) /
          (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a)) ∧
      (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * m (c, a)) /
          (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a)) ≤ hi

theorem T3_recall_bracket_label {p : C × A → ℝ} (hp : IsProb p) (h : A → ℝ) (s : ℝ)
    (hk m : C × A → ℝ) (H : Finset A) (lo hi : ℝ)
    (hlo : ∀ a ∈ H, lo * ∑ c, p (c, a) * hk (c, a) ≤ ∑ c, p (c, a) * (hk (c, a) * m (c, a)))
    (hhi : ∀ a ∈ H, ∑ c, p (c, a) * (hk (c, a) * m (c, a)) ≤ hi * ∑ c, p (c, a) * hk (c, a))
    (hden : 0 < ∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * hk (c, a)) :
    lo ≤ (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * (hk (c, a) * m (c, a))) /
          (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * hk (c, a)) ∧
      (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * (hk (c, a) * m (c, a))) /
          (∑ a ∈ H, ∑ c, pen p (outPen h) s (c, a) * hk (c, a)) ≤ hi

theorem T4_ratio (p g : α → ℝ) (s : ℝ) (U D : Finset α) (hU : ∀ y ∈ U, g y = 0)
    (hD : ∀ y ∈ D, g y = 1) (hpD : mass p D ≠ 0) (hZ : Z p (negPen g s) ≠ 0) :
    mass (pen p g s) U / mass (pen p g s) D = (mass p U / mass p D) * Real.exp s

theorem T4_log_odds {p g : α → ℝ} (hp : IsProb p) (s : ℝ) (U D : Finset α)
    (hU : ∀ y ∈ U, g y = 0) (hD : ∀ y ∈ D, g y = 1) (hpU : 0 < mass p U) (hpD : 0 < mass p D) :
    Real.log (mass (pen p g s) U / mass (pen p g s) D) = Real.log (mass p U / mass p D) + s

theorem tilt_tilt {p : α → ℝ} (hp : IsProb p) (f k : α → ℝ) :
    tilt (tilt p f) k = tilt p (fun y => f y + k y)

theorem tilt_zero {p : α → ℝ} (hp : IsProb p) : tilt p (fun _ => 0) = p

theorem md_isProb {p : α → ℝ} (hp : IsProb p) (r : α → ℝ) (η : ℝ) (n : ℕ) :
    IsProb (md p r η n)

theorem md_closed_form {p : α → ℝ} (hp : IsProb p) (r : α → ℝ) (η : ℝ) (n : ℕ) :
    md p r η n = tilt p (fun y => (n : ℝ) * η * r y)

theorem md_pen_eq {p : α → ℝ} (hp : IsProb p) (R g : α → ℝ) (η lam : ℝ) (n : ℕ) :
    md p (fun y => R y - lam * g y) η n = pen (md p R η n) g ((n : ℝ) * η * lam)

theorem md_T1_step {p : α → ℝ} (hp : IsProb p) (R g : α → ℝ) (hg : ∀ y, 0 ≤ g y) {η lam : ℝ}
    (hη : 0 ≤ η) (hlam : 0 ≤ lam) (n : ℕ) (A : Finset α) (hA : ∀ y ∈ A, g y = 0) :
    mass (md p R η n) A ≤ mass (md p (fun y => R y - lam * g y) η n) A
```
