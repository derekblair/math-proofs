# PR #178 · Counting and finding four-cycles from finite-field adjacency rank

**PASS · merge-ready for the exact finite-field rank theorem.** Both headline statements are unconditional in the stated input model. A fresh build and kernel replay passed for all 15 family modules. All 374 declarations use only the three standard axioms. There is no remaining mathematical hypothesis for this headline.

[Paper](preprints/low-rank-exact-c4/paper.pdf) · [Source](preprints/low-rank-exact-c4/paper.tex) · [Proof map](lean/docs/low-rank-exact-c4.md) · [Lean entry point](lean/MathProofs/RankC4.lean) · [Audit](lean/RankC4Audit.lean) · [Original statement](research/low-rank-exact-c4/PROOF.md)

## Scope and statement fidelity

The claim under review is the exact-rank theorem in the first two paragraphs of the original statement. The choice of a fixed field, a finite enumeration and an ordering of the vertex IDs describes ordinary input access. The public functions take the adjacency lists alone once the field and vertex types are fixed.

| Dossier requirement | Formal counterpart |
|---|---|
| Binary adjacency, no supplied rank, basis or compressed labels | `Adj X Y` is a family of finite neighbor sets. `matrix K A` maps membership to one and nonmembership to zero. `recover` begins with empty labels and uses the number of columns plus one as fuel. |
| Correct predictions also at unlisted positions over odd fields | `Frame.passes_iff` checks listed ones and equality of the predicted zero count to the complement size. Failure yields an actual nonzero residual entry by `Frame.pivot_spec`. |
| Rank dependence | `Frame.drop` proves strict decrease. `dimension` bounds the final dimension by the actual field rank. `tight` gives equality when no cutoff occurs. `fallback_iff` identifies the cutoff as $(\lvert X\rvert+\lvert Y\rvert+2)^3<q^d$. |
| Exact integer count without a table of all label pairs | `hist_eq`, `scaled` and `corr_eq` implement the correlations by integral projections. `Frame.diff` uses the bin at one. `Frame.counts_eq` uses a single diagonal subtraction per row. `load_sum` identifies four times the cardinality of the literal sorted rectangles. |
| An actual witness even with repeated labels | `located` fixes a row with positive load and filters the remaining lists against that one row. `Reports` gives the count, absence exactly on the empty set and membership for every returned tuple. |
| General undirected simple graphs, including cycles with chords | `Simple` requires symmetric loopless adjacency. `projects` gives four distinct vertices and edges in cyclic order. `double_cover` removes the two choices of alternating shore. `undirected_correct` sorts the witness into the same canonical representatives used in `cycles`. |
| Deterministic bit time for any fixed prime | The theorems quantify over every finite field $K$, hence include every prime field. For $q=\lvert K\rvert$, $N=\lvert X\rvert+\lvert Y\rvert+2$, $I=N+\sum_i\lvert A_i\rvert$ and $s=\lfloor\log_2(qN^3)\rfloor+2$, `Cost.time` has upper bound $64(q+4)q^2\,32^4(I+q^d)s^6$. On a simple graph the two copies double the vertex count and list volume. |

### Evaluation model and differences from the dossier

The replacement proof uses translated fibers over the field and signed integer histograms. It avoids the dossier's cyclotomic construction. Three correlations give all per-row loads. This permits a single partner scan in place of the dossier's repeated deletion queries. A cubic direct codegree scan permits an earlier cutoff than enumeration of four-tuples. The input promise and output specification are unchanged.

The Lean code defines a deterministic mathematical function, using finite sets and classical decidability. The explicit indexed cost model charges the actual dimension trace, the histogram recurrence and the selected terminal branch. It assumes shared tables, one-pass frequency accumulation, indexed rows and a fourth-power word charge per record. The paper describes how to realize those operations. The bounds do not describe compiler evaluation of the source as written. They do not certify a concrete bit machine, container implementation or benchmark. No low-rank promise on an edited matrix is used. The separate noisy-rank dossier, complementary rational-rank algorithm and claims about comparison families or priority are outside this verification.

## Provenance

The resumed head was `1da5b4de75c9418095d81f315f0b3c433326c82d`. Master `795e6ef3f1c3a2d6c3ae54bd4f6842a7d787f6c1` was already an ancestor. While verification was queued, master advanced to `c6deddc7dcd84b5b1845a59a65c07b5e27277985` through PR #175. Merge `cbf91c1a77d63cd1167fa36dd934ea76f969efd7` retained both imports and both manuscript entries. Compared with that master, the umbrella gained three lines, the contents gained two, and neither lost any lines. All 13 original research files in the PR are unchanged. The SHA-256 of the exact-rank statement is `47692632ea33be9ece43d21e600f15b77c42d790a26787af1fd10a5044866492`. The import and contents edits are additive. No fetched scripts or Git hooks were run.

Lean is pinned to `leanprover/lean4:v4.35.0`, Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine local package heads match the manifest and their tracked trees were clean.

## Independent finite controls

A new local integer implementation checked 1,992 cases, using each of $q=2,3,5$ on the same inputs. For each field there were 587 small bipartite matrices of sizes $0\times0$, $0\times2$, $2\times0$, $1\times3$, $2\times3$ and $3\times3$, one $20\times20$ forced fallback and all 76 labelled simple graphs on zero through four vertices. The fallback matrix is a two-by-two all-ones block with an identity block of order 18. It has a positive count. In each field 189 bipartite and ten simple cases returned witnesses. The checks compared projection-based loads with literal codegrees, tested exact divisions, enumerated sorted rectangles and enumerated canonical cyclic orders independently on the simple graphs. These are finite controls only.

## Verification on bakkie

The verified archive is `cbf91c1a77d63cd1167fa36dd934ea76f969efd7`. The family sources and audit are byte-identical to `b3a20ebc5640ba573d0941f2e2b11d3127c3b82d`. The preprint is byte-identical to the one at `1066778c6`. Only the status entry and this receipt changed after verification.

The initial wait for the missing shared lock ended with exit 143 before any build. After the file was provisioned, the clean run began at 14:09:12 UTC on 15 December 2026. Both the shared Git lock and `/tmp/math-lean-build.lock` were held for the Lean run and the subsequent PDF reproduction. The minimum observed available space before these operations was 1,646,848,131,072 bytes.

| Check | Result |
|---|---|
| Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` | Fresh project output directory, pinned precompiled dependencies, trust level zero, warnings treated as errors |
| Family build | All 14 component modules and the aggregate exited 0. The audit ran separately and exited 0. |
| Token scan | Zero whole-word matches for `sorry`, `admit` or `native_decide` across the 17 changed Lean files including the umbrella |
| Kernel replay | The intentionally missing module failed with the expected error. `leanchecker -v MathProofs.RankC4` exited 0. The 15 replayed names match both the source set and the build list exactly. |
| Axioms | 30 named prints, 374 declarations including 243 theorems, three standard axioms, zero nonstandard dependencies |
| Manuscript | Two separate Tectonic 0.17.0 renders matched each other and the committed PDF byte for byte. Both passed `qpdf --check`. All 16 fonts are embedded, with no overfull boxes, missing glyphs or unresolved references. |
| Scope | This run covers the new family and audit. The repository-wide umbrella was checked for the import union and prohibited tokens. |

### Elaborated statements and cost fields

```text
RankC4.headline (K : Type) [Field K] [Fintype K] {X Y : Type} [Fintype X] [Fintype Y] [LinearOrder X] [LinearOrder Y]
  (A : RankC4.Adj X Y) : RankC4.Reports (RankC4.rectangles A) (RankC4.answer K A) ∧ RankC4.Cost K A
RankC4.simple_headline (K : Type) [Field K] [Fintype K] {V : Type} [Fintype V] [LinearOrder V] (G : RankC4.Adj V V)
  (h : RankC4.Simple G) : RankC4.Reports (RankC4.cycles G) (RankC4.undirected K G) ∧ RankC4.Cost K G
def RankC4.Reports : {T : Type} → Finset T → ℕ × Option T → Prop :=
fun {T} s r => r.1 = s.card ∧ (r.2 = none ↔ s = ∅) ∧ ∀ (q : T), r.2 = some q → q ∈ s
structure RankC4.Cost (K : Type) [Field K] [Fintype K] {X Y : Type} [Fintype X] [Fintype Y] [LinearOrder X]
  [LinearOrder Y] (A : RankC4.Adj X Y) : Prop
number of parameters: 10
fields:
  RankC4.Cost.rank : (RankC4.recover K A).last.dim ≤ (RankC4.matrix K A).rank
  RankC4.Cost.exactRank : ¬RankC4.large (RankC4.recover K A).last →
      (RankC4.recover K A).last.dim = (RankC4.matrix K A).rank
  RankC4.Cost.fallback : RankC4.large (RankC4.recover K A).last ↔
      RankC4.order X Y ^ 3 < Fintype.card K ^ (RankC4.matrix K A).rank
  RankC4.Cost.reads : RankC4.large (RankC4.recover K A).last →
      RankC4.directReads A < Fintype.card K ^ (RankC4.matrix K A).rank
  RankC4.Cost.certified : RankC4.large (RankC4.recover K A).last ∨ RankC4.Frame.Exact A (RankC4.recover K A).last
  RankC4.Cost.table : Fintype.card K ^ (RankC4.recover K A).last.dim ≤ Fintype.card K * RankC4.order X Y ^ 3
  RankC4.Cost.count : ∑ i, RankC4.totals K A i ≤ RankC4.order X Y ^ 4
  RankC4.Cost.addresses : RankC4.work K A ≤ (Fintype.card K * RankC4.order X Y ^ 3) ^ 24
  RankC4.Cost.arithmetic : ∀ t ∈ (RankC4.recover K A).trace,
      ∀ (b : RankC4.Frame K X Y),
        b.dim = t → ∀ (i : X), RankC4.Fits (Fintype.card K * RankC4.order X Y ^ 3) 22 (b.adjusted i)
  RankC4.Cost.bits : 2 * (Fintype.card K * RankC4.order X Y ^ 3) ^ 24 <
      2 ^ RankC4.width (Fintype.card K) (RankC4.order X Y)
  RankC4.Cost.time : RankC4.bitWork K A ≤
      (RankC4.input A + Fintype.card K ^ (RankC4.matrix K A).rank) *
          RankC4.spanBits (Fintype.card K) (RankC4.order X Y) ^ 6 *
        (64 * (Fintype.card K + 4) * Fintype.card K ^ 2 * 32 ^ 4)
```

### Axiom audit

```text
'RankC4.hist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.corr_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.Frame.passes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.Frame.pivot_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.Frame.drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.fallback_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.direct_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.score_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.Frame.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.Frame.counts_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.load_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.located' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.totals_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.projects' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.double_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.undirected_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.histogram_work' depends on axioms: [propext]
'RankC4.fast' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.Fits.dividend' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.arithmetic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.address_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.word_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankC4.simple_headline' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.RankC4.Histogram 27
MathProofs.RankC4.Frame 45
MathProofs.RankC4.Collision 13
MathProofs.RankC4.Correlation 16
MathProofs.RankC4.Scores 32
MathProofs.RankC4.Rectangles 18
MathProofs.RankC4.Pivot 5
MathProofs.RankC4.Recovery 58
MathProofs.RankC4.Search 32
MathProofs.RankC4.Cover 27
MathProofs.RankC4.Work 35
MathProofs.RankC4.Arithmetic 20
MathProofs.RankC4.Bounds 26
MathProofs.RankC4.Main 20
MathProofs.RankC4 0
MODULES=15 DECLARATIONS=374 THEOREMS=243
AXIOMS=3 [Quot.sound, Classical.choice, propext] NONSTANDARD=0
```

### Replay

```text
replaying MathProofs.RankC4
replaying MathProofs.RankC4.Main
replaying MathProofs.RankC4.Bounds
replaying MathProofs.RankC4.Arithmetic
replaying MathProofs.RankC4.Work
replaying MathProofs.RankC4.Cover
replaying MathProofs.RankC4.Search
replaying MathProofs.RankC4.Rectangles
replaying MathProofs.RankC4.Scores
replaying MathProofs.RankC4.Recovery
replaying MathProofs.RankC4.Pivot
replaying MathProofs.RankC4.Frame
replaying MathProofs.RankC4.Correlation
replaying MathProofs.RankC4.Collision
replaying MathProofs.RankC4.Histogram
```

### Paper

[Rebuild instructions](preprints/low-rank-exact-c4/README.md) use the cached bundle and `SOURCE_DATE_EPOCH=1797292800`. Both declaration names in the paper were checked against the elaborated statements. The five pages give the input, sparse recovery, integral correlation, count and witness, and indexed bit bound in that order.

| File | SHA-256 |
|---|---|
| `paper.pdf` (5 pages, 63,814 bytes) | `819ffe605394e2880cc66ecd8b2c008308fa671c45b28ee4e66bfd6878aca71a` |
| `paper.tex` | `d662e2c9abcf332962b068bca72e885224de25237afabc30e6e33ddc89b726d1` |

## Reproduction

From the repository root, use the matching prebuilt dependency cache and the repository-pinned elan tools. This sequence uses a fresh project output directory and checks all family modules, independently of other manuscript families. The audit includes compiler-generated and private constants and rejects any additional axiom. The final comparison detects a replay that silently omits modules.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
exec 8< "$HOME/projects/math/math-proofs/.git/lean-build.lock"
exec 9< /tmp/math-lean-build.lock
flock -x 8
flock -x 9
space() {
  test "$(df -B1 --output=avail . | tail -1)" -ge 107374182400
}
space
S=$(mktemp -d "$HOME/projects/math/scratch/recheck-178.XXXXXXXX")
mkdir -p "$S/tree" "$S/lib/MathProofs/RankC4"
git -c core.hooksPath=/dev/null archive HEAD lean/MathProofs/RankC4 \
  lean/MathProofs/RankC4.lean lean/RankC4Audit.lean lean/lean-toolchain \
  lean/lakefile.lean lean/lake-manifest.json | tar -x -C "$S/tree"
cd "$S/tree/lean"
lean --version
mkdir .lake
ln -s "$HOME/lean-cache/mathlib-56a00585/packages" .lake/packages
export LEAN_NUM_THREADS=1 LEAN_PATH="$S/lib"
for d in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
if grep -Ewn 'sorry|admit|native_decide' MathProofs/RankC4/*.lean \
    MathProofs/RankC4.lean RankC4Audit.lean; then exit 1; else test "$?" -eq 1; fi
mods=()
for m in Histogram Collision Correlation Frame Pivot Recovery Scores \
    Rectangles Search Cover Work Arithmetic Bounds Main; do
  mods+=("MathProofs.RankC4.$m")
done
mods+=(MathProofs.RankC4)
printf '%s\n' "${mods[@]}" | sort > "$S/expected"
find MathProofs -name '*.lean' | sed 's/\.lean$//;s,/,.,g' | sort > "$S/sources"
diff -u "$S/sources" "$S/expected"
for m in "${mods[@]}"; do
  space
  p=${m//.//}
  lean --trust=0 -DwarningAsError=true -R . -o "$S/lib/$p.olean" "$p.lean"
done
space
lean --trust=0 -DwarningAsError=true RankC4Audit.lean | tee "$S/audit.log"
grep -F NONSTANDARD=0 "$S/audit.log"
test "$(grep -c 'depends on axioms' "$S/audit.log")" -eq 30
space
if leanchecker -v MathProofs.RankC4.Missing > "$S/missing" 2>&1; then
  exit 1
else
  test "$?" -eq 1
fi
grep -F 'Could not find any oleans for: MathProofs.RankC4.Missing' "$S/missing"
space
leanchecker -v MathProofs.RankC4 2>&1 | tee "$S/replay"
awk '/^replaying / {print $2}' "$S/replay" | sort > "$S/actual"
diff -u "$S/expected" "$S/actual"
```
