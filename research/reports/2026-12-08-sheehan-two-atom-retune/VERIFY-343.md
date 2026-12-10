# Verification of math-proofs PR #343

**Verdict: FAIL at the verified-Lean-proof + paper-PDF merge bar.**

**Exact reason:** PR #343 contains no Lean source at all. The headline theorem has no Lean statement and no Lean proof, so "Lean proof verified" cannot be established. The brief's rule therefore applies: no Lean statement of the headline theorem means FAIL at the headline bar.

- **PDF half:** met. `paper.pdf` was built, is 9 pages, and renders cleanly.
- **Mathematics:** independent of the bar, it checks out under non-Lean verification. An exact replay, an exhaustive all-root check, an independent re-implementation and an independent exact box certificate found no error.
- **What changes the verdict:** only adding Lean.

## Identity and scope

- Verified: 2026-12-09, America/Los_Angeles (2026-12-10 UTC).
- PR head: `10fa4c6203c992eb294c898d603a75734b805b0d` (expected `10fa4c62`). Merge base with `master`: `c8cec2d7c635ef5e67f8679d77d8278278858c02`.
- Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-343`, detached at the PR head. There was no branch switch.
- Dossier: `research/reports/2026-12-08-sheehan-two-atom-retune/`.

PR file list (`git diff --name-status c8cec2d7c..HEAD`, exit 0):

```text
A	research/reports/2026-12-08-sheehan-two-atom-retune/README.md
A	research/reports/2026-12-08-sheehan-two-atom-retune/two-atom-certificate.cjs
A	research/reports/2026-12-08-sheehan-two-atom-retune/zero-load-coefficients.json
```

**Inputs read in full:**
- The three dossier files. There is no PROOF file, and the README carries the written argument.
- The pinned construction the README cites: `7b82cdb1b725b4a4b050d1113ff93788a653c46c:research/reports/2026-12-08-sheehan-joint-sharp-loads/README.md`, which is #342 and is now on `origin/master`.
- `VERIFY-342.md` and the #342 `paper.tex` on `origin/master`.
- Liu–Liu–Ning, arXiv:2611.06985v1, §§2–3. This was read through a web fetch; the formulas below are transcriptions and agree with the definitions VERIFY-342 checked.

## Claimed theorem, stated exactly, and its scope

README §Scope, verbatim: *"On the specific 16-regular C384-based fixture in draft #342, pinned construction, for every deleted root the criterion (2.3) of Liu–Liu–Ning fails for some actual atom whenever the uniform weights satisfy 0 < 2β ≤ α < 1, with any 0 ≤ p ≤ 1."*

Precise form:

- **Setting.** G is the 384-vertex graph of #342 with red Hamilton cycle C. For a root ρ, B is the parity class opposite ρ. Each b ∈ B carries an independent Bernoulli(p) variable.
- **The family ℬ_ρ.** It is LLN's family of *distinct* atomic specifications E(D,R) with ρ ∉ D:
  - Z_D = D ∩ B;
  - R is a minimal transversal of {N_P(a) : a ∈ D∩A} that avoids Z_D;
  - μ(E) = α^|Z| β^|R| and Pr(E) = (1−p)^|Z| p^|R|;
  - Λ₀ and Λ₁ are as in LLN (2.1), and Φ(E) = ∏_{Z}(1+Λ₁) ∏_{R}(1+Λ₀) as in LLN (2.2).
- **Statement.** For every ρ ∈ {0,…,383}, all real α, β with 0 < 2β ≤ α < 1, and every p ∈ [0,1], some E ∈ ℬ_ρ has Pr(E)(μ(E)+Φ(E)) > μ(E). That is, LLN (2.3), the hypothesis of their Corollary 2.6, fails.

**Proof components (all prose or computation; none in Lean):**
1. Two atoms.
   - E⁺ = (∅, R⁺) with |R⁺| = 11 and Λ₀ = 15α¹⁵ on each coordinate. It forces p ≤ β/(1+15α¹⁵).
   - E⁰ = (Z⁰, ∅) with |Z⁰| = 15 and Φ(E⁰) = P₀ = ∏(1+Λ₁(z)). It forces 1−p ≤ α/P₀^{1/15}.
2. Exact enumeration of the 15 Λ₁ polynomials for each parity, at representative roots 0 and 1.
3. A dyadic box certificate that Q = α/P₀^{1/15} + β/(1+15α¹⁵) < 1 for α ≤ 15/16.
4. A high-α argument for 15/16 ≤ α < 1, using two integer inequalities.

**Honest scope.** This is a **computer-assisted, prose-proved obstruction**, explicitly *not* Lean certification; README line 5 says so.
- It concerns one graph, uniform monomial weights in the regime 2β ≤ α, and a uniform p.
- It is not a counterexample to Sheehan's conjecture, because G has a second Hamilton cycle.
- It is not a failure of Moser–Tardos itself.
- It says nothing about β > α/2, non-uniform weights, or other criteria or algorithms.
- It makes no priority claim.
- The README itself says: "No Lean replay for this extension is asserted or requested."

## Task 2 — Lean build from clean state

**There is nothing to build.** The dossier contains zero `.lean` files.

| Command (from worktree root) | Exit | Output |
| --- | ---: | --- |
| `git rev-parse HEAD` | 0 | `10fa4c6203c992eb294c898d603a75734b805b0d` |
| `git diff --name-only c8cec2d7c..HEAD -- '*.lean' \| wc -l` | 0 | `0` |
| `find research/reports/2026-12-08-sheehan-two-atom-retune -name '*.lean' \| wc -l` | 0 | `0` |
| `find research/reports/2026-12-08-sheehan-two-atom-retune \( -name '*.olean' -o -name '*.ilean' -o -name '*.lean' \) -print` | 0 | *(empty: no modules, no stale oleans to remove)* |
| `~/.elan/bin/lean +leanprover/lean4:v4.35.0 --version` | 0 | `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` |

- The repository pin (`lean/lean-toolchain`) is `leanprover/lean4:v4.35.0`, and it is installed. The absence of a Lean proof is therefore a scope fact, not a tooling failure.
- No Mathlib, Lake or olean cache was touched.

**Does any Lean file elsewhere in the repo state this theorem? No.**

| Command | Exit | Result |
| --- | ---: | --- |
| `rg -l -i 'sheehan\|retun\|two.?atom\|TwoAtom\|LiuLiuNing\|Harris' -g '*.lean' .` | 0 | Three unrelated files (see below) |
| `git grep -l -i -E '<same pattern>' origin/master -- '*.lean'` | 0 | The same three, plus #342's `SharpLoadsFixture.lean` |
| `git grep -l '2611.06985' origin/master -- '*.lean'` | 1 | None |

- The three unrelated files are `sheehan-six-orbit-generic-z2-z6/SheehanBlueDensityMoment.lean` and `sheehan-five-cyclic-orbits/{CutOrders,CaseCoverage}.lean`. They are orbit/cut-order programs with no α, β, atoms or Harris content.
- #342's `SharpLoadsFixture.lean` has six `decide` certificates about the *construction*: local degree, closure lists, root routing and two green edges. It is not in this PR and says nothing about weights, Φ, (2.3) or Q.

## Task 3 — sorry / admit / native_decide / axiom

| Command | Exit | Result |
| --- | ---: | --- |
| `rg -n -w 'sorry\|admit\|native_decide\|axiom' research/reports/2026-12-08-sheehan-two-atom-retune -g '*.lean'` | 1 | No matches |
| `grep -rnwE 'sorry\|admit\|native_decide\|axiom' research/reports/2026-12-08-sheehan-two-atom-retune` (all file types) | 1 | No matches |

- Counts: `sorry` 0, `admit` 0, `native_decide` 0, `axiom` 0. **These zeros are vacuous**, because there is no Lean source.
- There are no build warnings because no build exists.

## Task 4 — `#print axioms`

**Not applicable: no output exists.** There is no Lean declaration for any main theorem, so no `#print axioms` output can be produced. Full output: *(none)*.

## Task 5 — statement fidelity

**Lean against informal claim: cannot be assessed, because there is no Lean statement. This is a FAIL at the bar.**

I checked the prose and computation against their sources anyway.

**Matches with the sources:**
- **Criterion and definitions.** These match LLN §§2–3: (2.1) loads, (2.2) Φ, (2.3) `Pr(E)(μ(E)+Φ(E)) ≤ μ(E)`, μ = α^|Z|β^|R|, Pr = q^|Z|p^|R|, and ℬ formed from closures avoiding ρ.
  - The README's "normalized criterion P(E)+P(E)Φ(E)/μ(E) ≤ 1" is (2.3) divided by μ(E).
  - B = the parity opposite ρ follows from LLN's "at most one endpoint of C−ρ in A" on an even cycle.
- **The regime 2β ≤ α.** LLN imposes no such hypothesis. 2β ≤ α is the single-edge base case of their Lemma 3.5, and the README describes it accurately as "the one-edge cover constraint used in their proof … not assumed necessary for Harris's criterion".
  - The regime is non-vacuous and contains LLN's own (α, β) = (29/40, 14/40).
- **Script graph against the pinned #342 construction.** The two agree line by line: U₀ is K16 minus the i↔i+8 matching; U₁ and U₂ are K16 minus a 14-cycle and the Y-edge, with x_s joined to X_s; the filler is C46^7; b sits at local 2 (even) or 1 (odd).
  - An independent rebuild from the #342 prose confirmed: 14-regularity, disjointness of green from red, 2,688 green edges, no green edge between blocks, rotation by 192 as an automorphism of (G, C), and the second Hamilton cycle 4,6,5,7, which uses green edges {4,6} and {5,7}.

**Gaps in the dossier's own checking, each closed here:**
- **"For every deleted root".** The script computes only roots 0 and 1 and relies on a prose root-independence argument. I confirmed it **exhaustively for all 384 roots**: 1,152 intact-block instances and 0 discrepancies (see below).
- **E⁺ and Λ₀ = 15α¹⁵.** The pure-positive atom and its loads are argued only in prose; the script never checks them. I confirmed them with the dossier's own code (all roots) and with independent code (roots 0 and 1).
- **The JSON snapshot.** The script does not read it. It equals the recomputed loads exactly, for both parities.

**No weakening, vacuity or trivializing hypothesis was found.**

**Observation, not a defect.** The barrier is narrow: max Q ≈ 0.9978 on a float grid, and Q ≈ 0.9971 at LLN's own weights. It is still certified in exact integer and rational arithmetic, so floating point plays no role in the proof.

**Not verifiable by this lane:** the README's statements that "Peter independently checked …" and that an author external replay exited 0. Nothing here relies on them.

## Computational verification performed (non-Lean)

Dossier input hashes (`sha256sum`, exit 0). The script hash equals the README's stated hash. Inputs were unchanged at the end of the lane.

```text
181784a1a0590240e12c05511f7a7657218fac844169b7186aa936c127ba0a56  two-atom-certificate.cjs
1dbbf1773489c7082aa3c2689de78711c954f94d0b099b998fb2f044990e1df3  zero-load-coefficients.json
9563fa36f310bbc044f73cc6db7f5c5c814f0d45d48aabd9944499a57be5d281  README.md
```

### Author replay

Run from the dossier directory with Node.js v26.13.1:

```sh
node two-atom-certificate.cjs
```

Exit **0**, elapsed 1.46 s:

```text
odd-target {"n":1513,"skip":20,"pass":737,"maxDepth":19,"fail":null}
even-target {"n":1655,"skip":20,"pass":808,"maxDepth":19,"fail":null}
high-alpha boundary checks PASS
```

This matches the README's claims: 737 and 808 sufficient boxes, 20 empty boxes each, maximum depth 19, none undecided.

An earlier invocation wrapped in `/usr/bin/time` exited 127 because that binary does not exist on this machine; node never started.

### Independent checks

The scratch scripts are in `/tmp/claude-1000/s/281831282359/scratchpad/v343/`. They are ephemeral and are not part of the PR; their essential outputs are reproduced here.

| Script | Exit | What it checks | Result |
| --- | ---: | --- | --- |
| `node harness.cjs <dossier> <dump>` | 0 | Loads the dossier's unmodified function source. (1) Compares the JSON snapshot with recomputation. (2) For all 384 roots and every intact block of each required parity, checks that E⁰ exists with the representative Λ₁ histograms and that E⁺ exists with Λ₀ histogram `{"15,0":15}` on all 11 coordinates. | Snapshot equal for odd and even. `{"rootsChecked":384,"zeroAtomBlockChecks":576,"positiveAtomBlockChecks":576,"problems":0}` (176.5 s) |
| `python3 -I independent.py <dossier> <dump>` | 0 | No shared code. Builds the graph from the #342 prose and enumerates minimal transversals with **Berge's sequential algorithm**. | Root 0: 12,042 atoms; root 1: 12,630 atoms. Atom sets **identical** to the dossier's. Snapshot rows equal. E⁰ and E⁺ present. All Λ₀(r) = 15α¹⁵. |
| `python3 -I structure.py` | 0 | The README's local claims. | N_H[62] = {32,…,58,62}, and the constraint pairs are the step-two path 31–59 plus {61,63}. R⁺ is a minimal cover in both parities. N_H[23] = U₀∖{7} (odd) and N_H[16] = U₀∖{0} (even). Red neighbours of the zero lists, and every closure containing them, stay in the block. |
| `python3 -I graphprops.py` | 0 | Global graph facts. | 16-regular; 2,688 green edges; none between blocks; +192 automorphism; second Hamilton cycle valid. |
| `python3 -I boxes.py <dossier>` | 0 | Exact `Fraction` re-check of the box lemma with a **different split rule (quadrisection)**, plus the two boundary inequalities. | Odd: 1,605 boxes (1,161 proved, 43 empty), depth 10, 0 undecided. Even: 1,805 boxes (1,311 proved, 43 empty), depth 10, 0 undecided. Boundary: 9.7036 ≤ 18.2310 and 4.5 ≤ 6.2786, both true. Float grid max Q: 0.997617 at (0.731, 0.3545) odd, 0.997816 at (0.732, 0.3550) even. Q(29/40, 14/40): 0.997063 odd, 0.997251 even. |

**Conclusion of the non-Lean checks.** Within the stated scope, the theorem's computational and written components are correct as far as exact replay and independent re-derivation can show. That is not the Lean bar.

## Task 6 — paper PDF

`paper.tex` is titled *A Two-Atom Barrier to Uniform Weight Retuning at Degree Sixteen*, with author line **Derek Blair**. It contains:
- an abstract stating the exact scope, including "not formalized in Lean";
- the criterion and definitions, following LLN;
- Theorem 1, the construction recap, Lemmas 2–3 for the two atoms, and Table 1 (generated programmatically from the JSON);
- the box lemma, certificate and high-α argument;
- a proof of Theorem 1 and a float margin remark (flagged as not part of the proof);
- a verification section stating that **no Lean verification exists**, with the replay and independent-check results;
- a scope section and references ([1] LLN arXiv:2611.06985v1, [2] #342, [3] this dossier).

### TeX engine

The machine has no TeX Live (`pdflatex`, `xelatex`, `lualatex` and `latexmk` are all absent). The capability-declared Tectonic is **broken**:
- `~/.local/bin/tectonic` is a dangling symlink to `/usr/lib/chatgpt/resources/tectonic/tectonic`. That directory now holds only `compiler/*.py`.
- The bundled `detect_tectonic.py --json` reports `"status": "missing"` (exit 3).

An already-present **Tectonic 0.17.0** in the Codex runtime cache was used with `--only-cached`, so nothing was downloaded or installed:
- Binary: `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`.
- `--version` printed `Tectonic 0.17.0` (exit 0).

**Coordinator note:** the `~/capabilities/tectonic` install pointer is stale. This lane did not modify `~/capabilities`.

### Compile

Exact compile command, run from the dossier directory:

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/claude-1000/s/281831282359/scratchpad/v343/tex /home/derekblair/projects/math/math-proofs/worktrees/math-verify-343/research/reports/2026-12-08-sheehan-two-atom-retune/paper.tex
```

| Attempt | Exit | Outcome |
| --- | ---: | --- |
| Package probe (`probe.tex`: T1, lmodern, geometry, ams*, booktabs, array, url, hyperref) | 0 | All packages available offline |
| Draft 1 | 0 | PDF built. Overfull boxes: 79/86 pt (`\texttt` filename), 255 pt (64-hex SHA in running text), 1.2 pt, 0.7 pt. Two underfull boxes in the bibliography. |
| Draft 2: `[hyphens]{url}`, `\path` filenames, SHA moved to a quote, `\emergencystretch`, ragged bibliography, `\qedhere` | 0 | One 1.2 pt overfull box (box-lemma proof) |
| Draft 3: box-lemma proof restructured as a display | 0 | Clean |
| **Final**, after two wording edits ("indices modulo 4"; the independent-graph-check bullet) | **0** | **Clean**, finished 2026-12-10T03:15:29Z |

Final log scan, `rg -n '^LaTeX Warning:|^Package .* Warning:|^(Over|Under)full|Missing character:|^!' .../tex/paper.log`: exit **1**, no matches. Tectonic's stderr also carried 90 Fontconfig lines about the system font configuration. These are not LaTeX diagnostics, and VERIFY-342 saw the same lines.

The PDF was copied into the dossier with `cp -p` (exit 0), and the copy is byte-identical to the build output.

### PDF facts

- Path: `research/reports/2026-12-08-sheehan-two-atom-retune/paper.pdf`
- Absolute path: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-343/research/reports/2026-12-08-sheehan-two-atom-retune/paper.pdf`
- **Pages: 9**, US Letter (612 × 792 pt), PDF 1.5. Title and Author metadata are set: Author "Derek Blair".
- **File size: 105,525 bytes**
- **PDF SHA-256: `c149c414cca60f41a9aeb9230b07e09248c3e4038ddeb2c99a86e45beac3e17a`**
- TeX SHA-256: `da9c86c162762f17e9cdf0fbf53dc35907aaa70c9caf5c7c95195efa08625174`

Render checks:
- `pdfinfo paper.pdf` exited 0.
- `stat -c %s paper.pdf` exited 0 and printed 105525.
- `pdftotext -layout` exited 0.
- `pdftoppm -r 80 -png` exited 0 and produced 9 PNGs.

I inspected all 9 rendered pages. Title, author, mathematics, Table 1, code blocks, references and page numbers are legible, with no clipping, overlap, missing glyphs or broken references.

## Disk floor

Free space on `/home` was 1,656,758,222,848 bytes when first measured in bytes (during the Lean checks; `df -h` at lane start showed 1.6T available) and 1,656,730,873,856 bytes after the final compile. That is far above the 100 GB stop floor.

## Files changed

New and uncommitted (unstaged):

1. `research/reports/2026-12-08-sheehan-two-atom-retune/paper.tex`
2. `research/reports/2026-12-08-sheehan-two-atom-retune/paper.pdf`
3. `research/reports/2026-12-08-sheehan-two-atom-retune/VERIFY-343.md`

- The dossier inputs are unchanged; hashes are above.
- `BRIEF.md` and `launch-claude-lane.sh` at the worktree root already existed when the lane started and were not touched.
- No commit, push, PR operation, comment, branch switch, install or home-root file.
- Scratch material is only under `/tmp/claude-1000/s/281831282359/scratchpad/v343/`.

## What would be required to reach the bar

1. A Lean statement of the headline theorem. At minimum, the existence for each root of an atom violating (2.3), or the combined statement Q_t < 1 together with the two necessary inequalities.
2. A Lean proof of that statement, with standard axioms only. Natural pieces:
   - `decide`-style certificates for the 15 Λ₁ histograms per parity and for the E⁺ loads (the #342 fixture's style);
   - an exact rational box certificate plus the two boundary inequalities;
   - the short real-analysis reduction from (2.3) to the two inequalities.
