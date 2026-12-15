# PR #174 · Exact dealer entropy for pooled threshold exposure

**PASS for the pooled-exposure headline.** For disjoint threshold contexts the minimum dealer seed entropy is

$$
  b\log_2 |F|\ \text{bits},\qquad
  b=\min\!\left\{\sum_j k_j,\max\{B,\max_j k_j\}\right\}.
$$

The converse holds over every finite field. The construction assumes precisely the stated sufficient field sizes. It attains the same entropy for mixed openings, where qualified contexts can be revealed with separate authorization.

[Paper](preprints/pooled-threshold-exposure/paper.pdf) · [TeX](preprints/pooled-threshold-exposure/paper.tex) · [Lean proof map](lean/docs/pooled-threshold-exposure.md) · [Aggregate import](lean/MathProofs/PooledExposure.lean) · [Axiom audit](lean/PooledExposureAudit.lean) · [Original statement](research/pq-pooled-exposure-threshold-jets/PROOF.md)

## Statement check

The [source dossier](research/pq-pooled-exposure-threshold-jets/) contained a mathematical argument and replay material, with no Lean proof for this claim. The verification adds a proof from the model through the attaining dealer, with no supplied rank, determinant, interpolation or entropy certificates. The central statement is [`PooledExposure.headline`](lean/MathProofs/PooledExposure/Main.lean). Its universal lower bound and explicit existential witness use the same `cost` in bits. The standalone [`lower`](lean/MathProofs/PooledExposure/Lower.lean) requires no subfield or size hypothesis.

| Question from the statement | What the Lean theorem checks |
|---|---|
| Which observations are protected? | [`Plan` and `Protected`](lean/MathProofs/PooledExposure/Model.lean) use a finite context type and distinct local indices, `1 ≤ k j < n j`, and a natural budget. Each group must be capped. A single capped group is protected even when it exceeds the pooled budget. Multiple capped groups together are protected up to `B`. |
| What can the dealer do? | The same normalized, nonnegative finite law is used for all secret vectors. The dealer is an arbitrary function of the whole vector and the seed. The converse assumes neither linearity nor uniformity and allows any common share alphabet. A zero-mass seed may be dropped before applying zero-error recovery. |
| Do these definitions give the intended secrecy and recovery? | `SameView` tests every predicate of the selected cells for any two entire secret vectors. `Recovers` requires equal observed shares above a local cap to force equal local secrets across all inputs. Equivalently, on each attainable view there is a unique secret value. Recovery at exactly the threshold also suffices since larger sets contain a threshold subset. |
| Does the lower bound include the extreme budgets? | [`atom_bound`](lean/MathProofs/PooledExposure/Lower.lean) proves each seed has mass at most `1 / q^b`. The auxiliary capped set in [`one_cell`](lean/MathProofs/PooledExposure/Atom.lean) may exceed the prefix. The ordering uses a largest group below the largest cap and a partial group first in the pooled case. At or above the sum of caps the bound saturates there. The entropy sum uses base-two logarithms, including the zero-weight convention. |
| Does a sufficient field actually give a dealer? | `Large` requires `card E ≥ card J`, `n j ≤ card E − 1` and `[F:E] > ∑ e j * (k j − e j)` for every capped profile of total `b`. [`parameters`](lean/MathProofs/PooledExposure/Main.lean) supplies the distinct points, nonzero local points and scale. [`deal`](lean/MathProofs/PooledExposure/Scheme.lean) gives one field element per cell using a uniform vector of length `b`. |
| Why are all capped square projections invertible? | [The determinant](lean/MathProofs/PooledExposure/Determinant.lean) is expanded in rows. Repeated orders vanish. The remaining exponents occupy the claimed interval. The normalized constant equals a truncated determinant proved nonzero by [Vandermonde and Hermite interpolation](lean/MathProofs/PooledExposure/Rank.lean). The scale degree prevents another root. [`bad_scales`](lean/MathProofs/PooledExposure/Scales.lean) separately bounds the exceptional set by `M D` for `M` full rosters and degree bound `D`. Dividing by `q − 1` gives the sampling bound for nonzero scales. |
| What if some contexts qualify? | [`mixed`](lean/MathProofs/PooledExposure/Privacy.lean) counts each distinct set of size `a j` at charge `min (a j) (k j)`, with total at most `b`. The comparison requires agreement only on secrets whose groups exceed their caps. `Mixed.private` transfers the ordinary lower bound. |
| What is proved for adaptive reads? | [`Tree.exact_history`](lean/MathProofs/PooledExposure/Adaptive.lean) gives probability `q^(-charge)` for a consistent history and zero otherwise. [`Tree.simulation`](lean/MathProofs/PooledExposure/Online.lean) identifies this with the product of the simulator’s successive reply probabilities. The reference table indexes paths, with repeated reads agreeing. New reads beyond the cap use only the corresponding secret and observed local pairs. A public denial contributes no read. |
| Does the 128-bit example require an assumption? | [`Example.optimum`](lean/MathProofs/PooledExposure/Example.lean) instantiates eight groups of fifteen, threshold five, budget eight. The proof constructs the field embedding, checks degree 32 and maximum width 24, and gives an exact minimum of 1,024 bits. The comparison is eight uniform field words versus 32 for separate local coefficients, with 120 one-word shares in both cases. |

**Scope.** The result covers the offline share model and finite classical decision trees on allowed paths. Random choices independent of the dealer may be fixed and then averaged over. The proof gives the classical transcript law. It does not formalize a quantum state, coherent access, enforcement of a common budget, real transport or physical entropy collection. It also does not evaluate the other dossiers bundled in the branch, including the matching-policy and header results.

### Elaborated statements

The paper reference check printed the following types for the optimum and the unrestricted converse.

```text
PooledExposure.headline {J E F : Type} [Fintype J] [Field E] [Field F] [Algebra E F] [Fintype E] [Fintype F]
  (p : PooledExposure.Plan J) (B : ℕ) (h : PooledExposure.Large p B E F) :
  (∀ (V R : Type) [inst : Fintype R] (μ : PooledExposure.Law R) (d : (J → F) → R → PooledExposure.Shares p V),
      PooledExposure.Recovers p d →
        PooledExposure.Private p B μ d ∨ PooledExposure.Mixed p B μ d → PooledExposure.cost p B F ≤ μ.bits) ∧
    ∃ c,
      PooledExposure.Recovers p c.deal ∧
        PooledExposure.Private p B (PooledExposure.uniform (PooledExposure.Seed p B F)) c.deal ∧
          PooledExposure.Mixed p B (PooledExposure.uniform (PooledExposure.Seed p B F)) c.deal ∧
            (PooledExposure.uniform (PooledExposure.Seed p B F)).bits = PooledExposure.cost p B F

PooledExposure.lower {J F V R : Type} [Fintype J] [Fintype F] [Fintype R] {p : PooledExposure.Plan J}
  {μ : PooledExposure.Law R} {d : (J → F) → R → PooledExposure.Shares p V} {B : ℕ} [Nonempty F]
  (recov : PooledExposure.Recovers p d) (priv : PooledExposure.Private p B μ d) :
  ↑(PooledExposure.words p B) * Real.logb 2 ↑(Fintype.card F) ≤ μ.bits
```

## Provenance and integrity

The draft originally pointed to `7b3b5cd1767a133fa16701360121b60fef872607`. Merge `e546a1ea5b321a8fd0f49a7adf168cef6b1ce48a` integrated master `324d25f28ac9f7a1459ec0a558a6fd69b65c8106` before formalization, including PRs #149 and #167. Merge `972ce525739e2b5724ce1a2f77363b20b6376765` also integrates the subsequent master `41d9053bd0b1a5dca540707d52b6e35f491cf440` with unchanged proof inputs. The top-level Lean import list and contents retain the master entries. Original research files were treated as data. No dossier scripts ran and no Git hooks were used.

| Input | Identifier |
|---|---|
| Pooled `PROOF.md` SHA-256 | `1a488c6d48bfa4fc11823c2eb756aaa8354a6353491e58c1e03389b9244babeb` |
| Clean Lean source archive, including audit | `1f9958fab1dc0a382b8c7f76dd7eb71a45075343` |
| Paper and source commit | `e15718d9bb5ee34660a32cc9f263bef0ca72ba10` |

The following checks cover all 304 original research paths across 51 directories and all 66 Lean paths in the PR diff. The token search exited 1 with zero matches, including comments. Both content comparisons and the scoped whitespace check exited 0. The full whitespace check exited 2 due to 18 inherited research files, preserved byte for byte.

```bash
set -euo pipefail
git_no_hooks() { git -c core.hooksPath=/dev/null "$@"; }
original=7b3b5cd1767a133fa16701360121b60fef872607
base=41d9053bd0b1a5dca540707d52b6e35f491cf440
git_no_hooks merge-base --is-ancestor "$base" HEAD
mapfile -t legacy < <(git_no_hooks diff --name-only 324d25f28...$original -- research)
test "${#legacy[@]}" -eq 304
git_no_hooks diff --quiet "$original" HEAD -- "${legacy[@]}"
git_no_hooks diff --quiet 1f9958fab1dc0a382b8c7f76dd7eb71a45075343 HEAD -- \
  lean/MathProofs/PooledExposure lean/MathProofs/PooledExposure.lean \
  lean/PooledExposureAudit.lean lean/lean-toolchain lean/lake-manifest.json lean/lakefile.lean
mapfile -t files < <(git_no_hooks diff --name-only "$base" HEAD -- '*.lean')
echo "Lean files: ${#files[@]}"
if git_no_hooks grep -n -E -w 'sorry|admit|native_decide' HEAD -- "${files[@]}"; then
  exit 1
else
  test "$?" -eq 1
fi
git_no_hooks diff --check "$base" HEAD -- lean preprints/pooled-threshold-exposure CONTENTS.md VERIFY-174.md
if git_no_hooks diff --check "$base" HEAD > "$S/whitespace"; then
  exit 1
else
  test "$?" -eq 2
fi
grep '^research/' "$S/whitespace" | cut -d: -f1 | sort -u | wc -l
```

## Fresh verification on dominic

The project library output directory started empty. The only precompiled inputs were Lean and the pinned dependencies. The nine package revisions matched the manifest and their tracked trees were clean. The build covers all 16 family sources, their aggregate module and a separate audit. It excludes unrelated project families and the standalone research examples. A negative control required failure for an absent module before replaying the real modules. The replay list matched the complete build list exactly. The audit ran `#print axioms` on 27 named results and collected dependencies recursively for all 355 declarations, including private declarations. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`.

An earlier lock wait ended with exit 143 before the archive step. The fresh run started on 15 December 2026 at 12:31:38 UTC. It held `/tmp/dominic-lean-build.lock`, kept project outputs on the workshop volume and checked the 100 GiB root-space floor before each build. Kernel replay ran on CPU 15 with a single Lean thread.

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

### Exits and elapsed times

The archive, unpack, toolchain and dependency checks exited 0. `Missing` is the intentional negative control. `Names` checked all 30 distinct declarations cited by the paper. The PDF step includes two separate builds and the byte comparison.

```text
MathProofs.PooledExposure.Model EXIT=0 9.941s
MathProofs.PooledExposure.Atom EXIT=0 2.139s
MathProofs.PooledExposure.Lower EXIT=0 2.225s
MathProofs.PooledExposure.Weights EXIT=0 1.477s
MathProofs.PooledExposure.Determinant EXIT=0 3.702s
MathProofs.PooledExposure.Hermite EXIT=0 2.350s
MathProofs.PooledExposure.Rank EXIT=0 2.604s
MathProofs.PooledExposure.Scheme EXIT=0 2.206s
MathProofs.PooledExposure.Square EXIT=0 2.150s
MathProofs.PooledExposure.Privacy EXIT=0 1.894s
MathProofs.PooledExposure.Transcript EXIT=0 1.972s
MathProofs.PooledExposure.Adaptive EXIT=0 1.958s
MathProofs.PooledExposure.Online EXIT=0 2.238s
MathProofs.PooledExposure.Main EXIT=0 2.826s
MathProofs.PooledExposure.Example EXIT=0 2.538s
MathProofs.PooledExposure.Scales EXIT=0 1.955s
MathProofs.PooledExposure EXIT=0 1.868s
BUILD_OK 17
Audit EXIT=0 2.111s
Missing EXIT=1 6.072s
Replay EXIT=0 27.903s
REPLAY_OK 17
Names EXIT=0 2.022s
Names checked 30
PDF EXIT=0 5.280s
PAPER_OK
ALL_OK
```

### Axiom output

```text
'PooledExposure.one_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.pooled' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.atom_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.uniform_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.weight_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Rows.degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Rows.constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Rows.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.hermite' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.truncated_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.full_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.bad_scales' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Parameters.recovers' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Parameters.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Parameters.determined' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Parameters.square' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Parameters.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Parameters.uniform_capped' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Parameters.transcript_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Tree.exact_history' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Tree.simulation' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Example.max_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Example.large' depends on axioms: [propext, Classical.choice, Quot.sound]
'PooledExposure.Example.optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.PooledExposure.Model 63
MathProofs.PooledExposure.Atom 13
MathProofs.PooledExposure.Lower 23
MathProofs.PooledExposure.Weights 19
MathProofs.PooledExposure.Determinant 29
MathProofs.PooledExposure.Hermite 13
MathProofs.PooledExposure.Rank 11
MathProofs.PooledExposure.Scheme 38
MathProofs.PooledExposure.Square 10
MathProofs.PooledExposure.Privacy 10
MathProofs.PooledExposure.Transcript 9
MathProofs.PooledExposure.Adaptive 57
MathProofs.PooledExposure.Main 5
MathProofs.PooledExposure.Example 22
MathProofs.PooledExposure.Online 29
MathProofs.PooledExposure.Scales 4
MathProofs.PooledExposure 0
MODULES=17 DECLARATIONS=355 NONSTANDARD=0
```

## Paper and reproduction

The 6-page PDF was built from the same TeX bytes in two empty directories, three pdfLaTeX passes in each. The existing image `alexgshaw/overfull-hbox:20251031` had ID `sha256:67fe0ccc0ff2305d6fcb3652977d377b901bb7bd96904b6765835935574992e1`. Both runs used the same internal working directory and fixed epoch, with no network or shell escape. The two PDFs and the committed PDF compare byte for byte. All pages were inspected. The final passes reported no unresolved references or layout warnings.

| File | SHA-256 |
|---|---|
| `paper.tex` | `6b4f7f2a240599dd03984c31c7331c8744ca59d6216c1d2c2e4b2ed83ee71a38` |
| `paper.pdf` | `fcf32523b7acc58f04f89d4d17751053f7c47dff5ce74360f90a50bc89f9f2a5` |

Run these Bash commands from the repository root. Set `S` to an empty workshop directory, `PKG` to the existing pinned Lake packages directory and `LEAN_SYSROOT` to the matching Lean installation. The integrity checks above use the same scratch directory. The following sequence reproduces the build, replay, paper reference checks and both PDF builds.

```bash
set -euo pipefail
git_no_hooks() { git -c core.hooksPath=/dev/null "$@"; }
guard_disk() {
  df -h / "$S"
  test "$(df -B1 --output=avail / | tail -1)" -ge 107374182400
}
guard_disk
exec 9>>/tmp/dominic-lean-build.lock
flock 9
guard_disk
mkdir "$S/tree" "$S/lib" "$S/tmp"
export TMPDIR="$S/tmp" LEAN_NUM_THREADS=1
git_no_hooks archive 1f9958fab1dc0a382b8c7f76dd7eb71a45075343 \
  lean/MathProofs/PooledExposure lean/MathProofs/PooledExposure.lean \
  lean/PooledExposureAudit.lean lean/lean-toolchain lean/lake-manifest.json \
  lean/lakefile.lean | tar -x -C "$S/tree"
src="$S/tree/lean"
bin="$LEAN_SYSROOT/bin"
test "$(cat "$src/lean-toolchain")" = leanprover/lean4:v4.35.0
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
modules=()
for name in Model Atom Lower Weights Determinant Hermite Rank Scheme Square \
    Privacy Transcript Adaptive Online Main Example Scales; do
  modules+=("MathProofs.PooledExposure.$name")
done
modules+=(MathProofs.PooledExposure)
compile=("$bin/lean" --trust=0 -DwarningAsError=true)
for m in "${modules[@]}"; do
  guard_disk
  file="${m//.//}"
  mkdir -p "$(dirname "$S/lib/$file.olean")"
  "${compile[@]}" -R "$src" -o "$S/lib/$file.olean" "$src/$file.lean"
done
guard_disk
"${compile[@]}" "$src/PooledExposureAudit.lean" | tee "$S/audit.log"
grep -F 'NONSTANDARD=0' "$S/audit.log"
check=(taskset -c 15 nice -n 10 "$bin/leanchecker" -v)
guard_disk
if "${check[@]}" MathProofs.PooledExposure.DoesNotExist > "$S/missing.log" 2>&1; then
  exit 1
else
  test "$?" -eq 1
fi
grep -F 'Could not find any oleans for: MathProofs.PooledExposure.DoesNotExist' "$S/missing.log"
guard_disk
"${check[@]}" MathProofs.PooledExposure 2>&1 | tee "$S/replay.log"
printf '%s\n' "${modules[@]}" | sort > "$S/expected"
awk '/^replaying / { print $2 }' "$S/replay.log" | sort > "$S/actual"
diff -u "$S/expected" "$S/actual"
git_no_hooks show e15718d9bb5ee34660a32cc9f263bef0ca72ba10:preprints/pooled-threshold-exposure/paper.tex > "$S/paper.tex"
python3 - "$S" <<'PY'
import pathlib, re, sys
d = pathlib.Path(sys.argv[1])
names = sorted(set(re.findall(r'\\decl\{([\w.]+)\}', (d/'paper.tex').read_text())))
(d/'PaperNames.lean').write_text('import MathProofs.PooledExposure\n' +
    ''.join('#check PooledExposure.' + n + '\n' for n in names))
PY
guard_disk
"${compile[@]}" "$S/PaperNames.lean"
for name in proofA proofB; do
  guard_disk
  T="$S/$name"
  mkdir "$T"
  cp "$S/paper.tex" "$T/"
  docker run --rm --pull=never --network none --cap-drop ALL --security-opt=no-new-privileges \
    -e SOURCE_DATE_EPOCH=1797292800 -e FORCE_SOURCE_DATE=1 \
    -v "$(realpath "$T"):/work" -w /work --entrypoint /bin/sh \
    alexgshaw/overfull-hbox:20251031 -ec \
    'for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex > "pass$i.log"; done'
  pdfinfo "$T/paper.pdf"
  pdffonts "$T/paper.pdf"
  pdftotext -layout "$T/paper.pdf" "$T/paper.txt"
  pdftoppm -scale-to 700 -png "$T/paper.pdf" "$T/p"
  sha256sum "$T"/paper.{tex,pdf}
done
cmp "$S/proofA/paper.pdf" "$S/proofB/paper.pdf"
git_no_hooks show e15718d9bb5ee34660a32cc9f263bef0ca72ba10:preprints/pooled-threshold-exposure/paper.pdf | cmp - "$S/proofB/paper.pdf"
exec 9>&-
```
