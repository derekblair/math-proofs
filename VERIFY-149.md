# PR #149 verification

**Scoped verification passed through shore order twelve.** The graph theorem is unconditional under the stated two-cycle and cut hypotheses. Lean 4.35.0 built all 250 scoped modules with warnings as errors and replayed them in the kernel on one core. The audit found only `propext`, `Classical.choice` and `Quot.sound` across 16,025 declarations. The 12-page paper was reproduced byte for byte. [GitHub CI](https://github.com/derekblair/math-proofs/pull/149/checks) is tracked on the PR for the current commit.

This [draft PR](https://github.com/derekblair/math-proofs/pull/149) extends the [order-ten verification](https://github.com/derekblair/math-proofs/blob/ef7d9382d12cd9bde7c6aca59fee6cb5bc83378c/VERIFY-149.md), which checked 95 modules and 13,193 declarations. The [earlier order-five verification](https://github.com/derekblair/math-proofs/blob/8ad8a0967457e9271cdb806ec1380b297f10a7fe/VERIFY-149.md) covered 34 modules and 6,527 declarations.

## Part I · Baseline

At `7d980fd74aae04cb8e1c950d53a238c3ea9e2a91` the two library files checked a nine-vertex guard calculation and a 22-vertex fixture's two matching enumerations and alternate ordering. These finite computations did not imply the cut theorems. The [first receipt](https://github.com/derekblair/math-proofs/blob/a80c41b928b9970785e570aa7906f5e7cbe7efce/VERIFY-149.md) recorded the twelve-module intermediate result. The six-cut theorem was complete but the eight-cut support argument still required `IsEmpty EightCutParityModel`.

On resuming at `c19476dde5ed125459a53b6d12c7310264ba951b`, I found the 13 refutations and their application to the support theorem already on the branch. I checked the graph statements and the certificate reduction, extended the proofs and rebuilt the entire scope. The earlier receipt records that run.

## Part II · What the graph theorems prove

Let `R` be a Hamilton cycle of a finite simple 4-regular graph. Suppose the remaining edges form two blue cycles spanning complementary vertex sets `X` and `Xᶜ`. Count cut edges by label, permitting coincident endpoints. Cycles are undirected edge sets.

* [Six edges](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.sixCut_twoCycle_headline` gives another all-six Hamilton cycle or at least nine distinct two-element subsets of the cut, each the exact crossing set of a Hamilton cycle. Either alternative implies a second cycle.
* [Eight edges with a support condition](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.eightCut_support_headline` gives a second Hamilton cycle using two, four or eight cut edges when either singleton support graph or either complement lacks a perfect matching. A singleton support edge requires a spanning path and a complementary three-path cover on the remaining labels. The complement uses the 28 unordered pairs of distinct labels.
* [Eight edges with a short shore](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.eightCut_short_shore_headline` gives the same conclusion if either shore has at most twelve vertices, without a matching condition or a bound on the other shore. The [short-shore argument](lean/MathProofs/Sheehan/EightCutShort.lean) constructs the required covers directly on the square and pentagon.
* [Obstructions](lean/MathProofs/Sheehan/WeakConnectivity.lean) — for each positive `k`, a single four-vertex-connected simple quartic graph on `40k` vertices has a family of `7^k` distinct Hamilton cycles failing the weak blue-domination criterion. [Packing](lean/MathProofs/Sheehan/QuarticPacking.lean) bounds the largest distance-three packing in any simple quartic skeleton of order `m` between `⌈m/17⌉` and `⌊m/5⌋`. The [22-vertex graph](lean/Mathproofs/Combinatorics/SheehanFixtureConnectivity.lean) is also quartic and four-vertex-connected, by four internally disjoint routes from each of four roots.

These statements correspond to the dossier's [six-cut dichotomy](research/reports/2026-11-29-sheehan-three-cut/sheehan-six-red-cut-two-blue.md), [eight-cut support theorem](research/reports/2026-11-29-sheehan-three-cut/sheehan-eight-support.md) and [exponential obstruction family](research/reports/2026-11-29-sheehan-three-cut/MANY-HAMILTON-WEAK-OBSTRUCTIONS.md). The [proof map](lean/docs/sheehan-hamilton-switching-cuts.md) also covers the Berman and Thomason parity theorems, four-cut switching with its precise mark restrictions, the alternating-rectangle criterion and the odd-shore family.

### How the certificate premise was discharged

[EightCutParity](lean/MathProofs/Sheehan/EightCutParity.lean) constructs the parity data under the assumption that no other Hamilton cycle uses two, four or eight cut edges. The proof imposes no condition on six-crossing cycles. The missing-matching restriction on one shore is added only for the support theorem. [ModelReduction](lean/MathProofs/Sheehan/EightCutCert/ModelReduction.lean) identifies all 105 matchings, proves the eight-bit profile identities and reduces the odd pairing to 13 representatives. Its `origClause_sound` proves the original clauses on 448 Boolean variables from the model. The [kernel checker](lean/MathProofs/Sheehan/EightCutCert/RupKernel.lean) proves soundness of reverse unit propagation. Across `Orbit00` through `Orbit12`, the proof checks 7,679 initial clauses and 2,741 derived clauses, ending in an empty clause for each representative. Thus [`Sheehan.EightCutParity.eightCutParityModel_isEmpty`](lean/MathProofs/Sheehan/EightCutCert/Unsat.lean) supplies the premise of `eightCut_support_second_hamilton_of_unsat`. The exported graph theorem takes no SAT or certificate-validity premise. The dossier's separate 737,806-step external refutation is unnecessary.

## Part III · Support-free eight-cut theorem through order ten

The starting head was `8ad8a0967457e9271cdb806ec1380b297f10a7fe`. The two GitHub builds on that commit were queued at the initial check. Both later passed ([first run](https://github.com/derekblair/math-proofs/actions/runs/49165728951/job/151244688438), [second run](https://github.com/derekblair/math-proofs/actions/runs/49165724472/job/151244673886)). These results apply only to the starting commit. The branch already contained the then-current base `f0a66022fe9b7eec848bc0075aabe561c883d7dc`. The subsequent base updates through `1b5b27b92b65a74729239bc75202a4b1fa0a23c7` preserved both families of imports and catalog entries. None of those base updates changed the scoped Lean sources, pins or audit.

That stage covered **6, 7, 8, 9 and 10**. Either shore can be short, the other has arbitrary size, and cut edges may share endpoints. No six-crossing splice is required. The conclusion still prescribes **two, four or all eight** crossing edges on a Hamilton cycle distinct from the reference.

* [Reduction](lean/MathProofs/Sheehan/EightCutShort.lean) — `second_of_no_shore` retains the actual short shore and the parity consequences of a counterexample. No matching restriction enters this reduction.
* [Coverage](lean/MathProofs/Sheehan/EightCutCensus/Search.lean) — after [cyclic numbering](lean/MathProofs/Sheehan/EightCutCensus/Frame.lean), the red paths use `n − 4` diagonals. [Maximality](lean/MathProofs/Sheehan/EightCutCensus/Symmetry.lean) justifies pruning by rotations and reflections. `check_sound` and `exhaustive` account for every branch, including insufficient remaining diagonals, an excessive degree and a closed component without labels. The proof does not assume an orbit count.
* [Parity](lean/MathProofs/Sheehan/EightCutCensus/Closure.lean) — the reference completion is odd on the other shore. Each of five lists contains an odd completion, even after any relabelling preserving the reference pairing. The proof checks the implication on all 256 coordinate words.
* [Local witnesses](lean/MathProofs/Sheehan/EightCutCensus/Certificate.lean) — one list is excluded in full. A two-cover realizing the artificial pairing on either block forces the opposite split bit to vanish. Either two supported singleton pairs force the corresponding singleton bits to vanish as well, or all three splits vanish. In either case the pair and sum equations force even parity. [Walk verification](lean/MathProofs/Sheehan/EightCutCensus/Paths.lean) checks actual edges, labels, degrees and coverage. Four ten-vertex witnesses use [explicit partitions](lean/MathProofs/Sheehan/EightCutCensus/Literal.lean) for singleton support. All other singleton tests use deletion of a blue edge joining distinct red paths.
* [Assembly](lean/MathProofs/Sheehan/EightCutCensus/Result.lean) — the [hexadecimal decoder](lean/MathProofs/Sheehan/EightCutCensus/Packed.lean) only supplies data to the same checker. `order10` joins 47 [subtrees](lean/MathProofs/Sheehan/EightCutCensus/Ten/) and smaller branches. The graph theorem has no external premise about computation, SAT, LRAT or the certificate search.

| Order | Path certificates | Symmetry | Too few candidates | Excess degree | Closed component |
|---:|---:|---:|---:|---:|---:|
| [6](lean/MathProofs/Sheehan/EightCutCensus/Order6.lean) | 6 | 15 | 3 | 0 | 0 |
| [7](lean/MathProofs/Sheehan/EightCutCensus/Order7.lean) | 29 | 70 | 13 | 2 | 1 |
| [8](lean/MathProofs/Sheehan/EightCutCensus/Order8.lean) | 242 | 439 | 100 | 13 | 16 |
| [9](lean/MathProofs/Sheehan/EightCutCensus/Order9.lean) | 2,273 | 3,323 | 942 | 269 | 187 |
| [10](lean/MathProofs/Sheehan/EightCutCensus/Order10.lean) | 25,325 | 31,816 | 11,310 | 6,156 | 2,759 |

These are counts of proof-tree leaves. The 27,875 path certificates plus the square and pentagon agree with the dossier's counts for the covered orders. The argument uses its own witnesses and does not verify the dossier's programs or require that the witnesses be pairwise inequivalent.

## Part IV · Support-free orders eleven and twelve

Work resumed at `ef7d9382d12cd9bde7c6aca59fee6cb5bc83378c`. Both checks on that starting commit were queued at the initial check and at 14:35 UTC on 14 December 2026. Their live results are available in the [first run](https://github.com/derekblair/math-proofs/actions/runs/49207969792/job/151380726971) and [second run](https://github.com/derekblair/math-proofs/actions/runs/49207964798/job/151380710685). The branch incorporates master through `da5b02b57332d8bb6ef0ba17f49e68acb5c378a1` and retains both sets of imports and catalog entries. The base updates left the scoped Lean sources and pins unchanged. The original dossier files remained data only. I generated new witnesses from the cyclic graph formulation in separate scratch space.

**Claim.** In the two-cycle setting of Part II with exactly eight crossing edges, either `X.card ≤ 12` or `Xᶜ.card ≤ 12` suffices. The second cycle uses exactly two, exactly four or all eight crossing edges. Neither a bound on the larger shore nor a restriction on singleton support occurs in the theorem.

**Why the enumeration is exhaustive.** [Choose a maximal binary word](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Range.lean) for the red diagonals over all cyclic numberings. For each prefix, the all-zero and all-one suffixes give the lower and upper words. Every completion includes the lower edges and is contained in the upper set. [Successor checks](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Interval.lean) account for consecutive prefixes, and `combine` joins half-open batch ranges. The ranges run from zero to the exclusive upper bound `2^44` or `2^54`. [Pruning](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Prune.lean) checks each size, degree, symmetry or closed-component obstruction. The proof allows ties in the choice of a maximal word.

**Why the witnesses suffice.** A [bit column](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Bits.lean) gives one bit per interval. [Cover](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Cover.lean) proves the pointwise degree, endpoint multiplicity and reachability checks give actual path covers. [Pool](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Pool.lean) checks that the two-covers use available edges and have the claimed port labels. [Block](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Block.lean) rules out an entire list of possible odd completions. The [batch theorem](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Check.lean) validates every active witness and handles exceptional cases using the original walk verifier. Multiple kernel reductions limit memory use. The [decoder](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Decode.lean) supplies ordinary natural numbers. The soundness theorem applies to arbitrary input tables.

| Order | Diagonals | Batches | Intervals | Column certificates | Walk certificates | Of which use explicit partitions |
|---:|---:|---:|---:|---:|---:|---:|
| [11](lean/MathProofs/Sheehan/EightCutCensus/Order11.lean) | 44 | [16](lean/MathProofs/Sheehan/EightCutCensus/Eleven/) | 1,007,957 | 311,212 | 67 | 6 |
| [12](lean/MathProofs/Sheehan/EightCutCensus/Order12.lean) | 54 | [127](lean/MathProofs/Sheehan/EightCutCensus/Twelve/) | 15,166,203 | 4,181,008 | 1,197 | 276 |

The two certificate columns sum to 311,279 and 4,182,205, respectively. Adding the 27,875 certificates for sizes six through ten and the two direct sizes gives 4,521,361 cases, in agreement with the [short-side note](research/reports/2026-11-29-sheehan-three-cut/sheehan-eight-short-side.md). The proof uses no premise about orbit counts and does not certify that different witnesses lie in different orbits.

### Remaining scope

A counterexample to the prescribed crossing conclusion would require at least thirteen vertices on both shores. The unrestricted eight-cut case and Sheehan's conjecture remain open.

For the [locked-matching fixture](research/reports/2026-11-29-sheehan-three-cut/BOTH-FIXED-MATCHINGS-LOCKED.md), Lean verifies that each phase of the enumeration returns 22 entries and one passes the connectivity test. It also checks an alternate cyclic ordering, regularity and vertex connectivity. The formalization does not yet prove that the enumeration represents every Hamilton cycle retaining the matching, that every minimum edge cut isolates a vertex or that the graph has exactly 5,051 Hamilton cycles.

Further claims outside this audit include the lift for arbitrary quartic skeletons, the remaining four-cut census and nonaligned cases, multi-component extensions and exploratory notes. The standalone research files are outside the library build.

## Reproduction and observed results

The build used a fresh archive of `d2c4e335c5cb7aaeb5fa05dd733afc9d1d5112b4`. All scoped Lean sources, including the audit, are identical on the branch containing this receipt. The [paper](preprints/sheehan-hamilton-switching-cuts/paper.pdf) and [source](preprints/sheehan-hamilton-switching-cuts/paper.tex) are from `f79c90d1ba8ab2408a29194c3a49c20a96e96cd4`. The nine existing dependency checkouts matched the revisions in `lean/lake-manifest.json` and had no tracked changes. The build reused the pinned toolchain and dependency libraries. Its only project output path started empty.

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

Git operations used `-c core.hooksPath=/dev/null`. The dossier scripts and programs were treated as data. The project outputs stayed on the workshop volume. Each build ran with the shared lock on `dominic` and a 100 GiB free-space check on root. Root had 114 GiB free when queued and 113 GiB when compilation began. The negative control and full kernel replay ran with `LEAN_NUM_THREADS=1` on CPU 15. The commands below hold the lock across the sequence.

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
git_no_hooks archive d2c4e335c5cb7aaeb5fa05dd733afc9d1d5112b4 \
  lean/MathProofs/Sheehan lean/MathProofs/Sheehan.lean lean/SheehanAudit.lean \
  lean/lean-toolchain lean/lake-manifest.json lean/lakefile.lean \
  lean/Mathproofs/Combinatorics/{SheehanOddGuardModule,SheehanBothFixedMatchings,SheehanFixtureConnectivity}.lean | tar -x -C "$S/tree"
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
"$bin/lean" --trust=0 -DwarningAsError=true "$src/SheehanAudit.lean"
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
```

The archive, extraction, dependency and version checks exited 0. All 250 scoped library modules (113,267 source lines) built with warnings as errors. This local run covers the Sheehan family and its three companion modules. The intentionally missing module returned 1 with the expected diagnostic. The full replay exited 0 in 7477.08 seconds. Its verbose module list agreed exactly with the build list.

| Module | Lean exit | Build seconds | Kernel replay |
|---|---:|---:|---|
| `MathProofs.Sheehan.Multigraph` | 0 | 23.95 | replayed |
| `MathProofs.Sheehan.Thomason` | 0 | 5.58 | replayed |
| `MathProofs.Sheehan.PortCut` | 0 | 4.10 | replayed |
| `MathProofs.Sheehan.SixCut` | 0 | 8.87 | replayed |
| `MathProofs.Sheehan.FourCutSwitching` | 0 | 9.84 | replayed |
| `MathProofs.Sheehan.EightCutRectangles` | 0 | 25.17 | replayed |
| `MathProofs.Sheehan.EightCutParity` | 0 | 6.76 | replayed |
| `MathProofs.Sheehan.EightCutCert.RupKernel` | 0 | 0.76 | replayed |
| `MathProofs.Sheehan.EightCutCert.Tables` | 0 | 91.85 | replayed |
| `MathProofs.Sheehan.EightCutCert.ModelReduction` | 0 | 10.88 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit00` | 0 | 13.09 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit01` | 0 | 4.23 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit02` | 0 | 18.98 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit03` | 0 | 6.44 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit04` | 0 | 13.71 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit05` | 0 | 9.14 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit06` | 0 | 20.40 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit07` | 0 | 8.67 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit08` | 0 | 6.63 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit09` | 0 | 7.44 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit10` | 0 | 16.73 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit11` | 0 | 4.07 | replayed |
| `MathProofs.Sheehan.EightCutCert.Orbit12` | 0 | 17.08 | replayed |
| `MathProofs.Sheehan.EightCutCert.Unsat` | 0 | 1.29 | replayed |
| `MathProofs.Sheehan.WeakDomination` | 0 | 7.28 | replayed |
| `MathProofs.Sheehan.QuarticPacking` | 0 | 1.36 | replayed |
| `MathProofs.Sheehan.EightCutShort` | 0 | 4.48 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Frame` | 0 | 1.54 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Paths` | 0 | 1.34 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Literal` | 0 | 1.41 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Closure` | 0 | 2.94 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Certificate` | 0 | 1.41 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Packed` | 0 | 1.21 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Symmetry` | 0 | 1.36 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Search` | 0 | 1.50 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Order6` | 0 | 1.60 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Order7` | 0 | 3.79 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Order8` | 0 | 31.07 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Order9` | 0 | 321.13 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch00` | 0 | 79.52 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch01` | 0 | 22.59 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch02` | 0 | 23.01 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch03` | 0 | 169.53 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch04` | 0 | 25.21 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch05` | 0 | 184.39 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch06` | 0 | 180.25 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch07` | 0 | 147.08 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch08` | 0 | 121.77 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch09` | 0 | 104.69 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch10` | 0 | 40.58 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch11` | 0 | 37.65 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch12` | 0 | 186.44 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch13` | 0 | 168.11 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch14` | 0 | 119.66 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch15` | 0 | 156.70 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch16` | 0 | 143.36 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch17` | 0 | 98.38 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch18` | 0 | 75.52 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch19` | 0 | 61.90 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch20` | 0 | 190.98 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch21` | 0 | 111.95 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch22` | 0 | 129.76 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch23` | 0 | 86.57 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch24` | 0 | 93.18 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch25` | 0 | 67.60 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch26` | 0 | 207.92 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch27` | 0 | 59.64 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch28` | 0 | 102.96 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch29` | 0 | 69.87 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch30` | 0 | 49.84 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch31` | 0 | 198.63 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch32` | 0 | 59.54 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch33` | 0 | 87.97 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch34` | 0 | 85.58 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch35` | 0 | 163.91 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch36` | 0 | 42.42 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch37` | 0 | 76.35 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch38` | 0 | 70.75 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch39` | 0 | 34.02 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch40` | 0 | 84.91 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch41` | 0 | 82.12 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch42` | 0 | 150.38 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch43` | 0 | 70.60 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch44` | 0 | 140.37 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch45` | 0 | 87.75 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Ten.Batch46` | 0 | 33.32 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Order10` | 0 | 23.39 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Bits` | 0 | 1.39 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Interval` | 0 | 1.46 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Range` | 0 | 1.43 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Prune` | 0 | 1.39 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Cover` | 0 | 1.31 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Pool` | 0 | 1.37 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Block` | 0 | 1.43 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Check` | 0 | 1.31 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Data` | 0 | 1.31 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Parallel.Decode` | 0 | 1.57 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch000` | 0 | 21.02 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch001` | 0 | 19.69 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch002` | 0 | 26.45 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch003` | 0 | 18.91 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch004` | 0 | 17.82 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch005` | 0 | 20.44 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch006` | 0 | 18.35 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch007` | 0 | 19.78 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch008` | 0 | 18.24 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch009` | 0 | 18.01 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch010` | 0 | 16.78 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch011` | 0 | 15.95 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch012` | 0 | 17.33 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch013` | 0 | 19.25 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch014` | 0 | 19.11 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Eleven.Batch015` | 0 | 25.63 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Order11` | 0 | 1.64 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch000` | 0 | 28.92 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch001` | 0 | 26.71 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch002` | 0 | 24.75 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch003` | 0 | 23.72 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch004` | 0 | 22.62 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch005` | 0 | 28.98 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch006` | 0 | 30.53 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch007` | 0 | 25.83 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch008` | 0 | 32.62 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch009` | 0 | 47.22 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch010` | 0 | 35.35 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch011` | 0 | 21.32 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch012` | 0 | 31.11 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch013` | 0 | 31.95 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch014` | 0 | 41.17 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch015` | 0 | 38.94 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch016` | 0 | 44.83 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch017` | 0 | 28.79 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch018` | 0 | 45.45 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch019` | 0 | 38.18 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch020` | 0 | 37.75 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch021` | 0 | 39.83 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch022` | 0 | 31.96 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch023` | 0 | 40.17 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch024` | 0 | 37.36 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch025` | 0 | 37.91 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch026` | 0 | 37.33 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch027` | 0 | 40.51 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch028` | 0 | 25.15 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch029` | 0 | 23.59 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch030` | 0 | 21.39 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch031` | 0 | 20.09 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch032` | 0 | 20.43 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch033` | 0 | 22.64 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch034` | 0 | 22.50 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch035` | 0 | 26.35 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch036` | 0 | 21.39 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch037` | 0 | 19.90 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch038` | 0 | 20.62 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch039` | 0 | 21.14 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch040` | 0 | 22.31 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch041` | 0 | 21.06 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch042` | 0 | 21.94 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch043` | 0 | 19.27 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch044` | 0 | 26.65 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch045` | 0 | 20.92 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch046` | 0 | 18.63 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch047` | 0 | 19.78 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch048` | 0 | 21.51 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch049` | 0 | 21.45 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch050` | 0 | 21.37 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch051` | 0 | 21.12 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch052` | 0 | 23.65 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch053` | 0 | 22.45 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch054` | 0 | 27.25 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch055` | 0 | 34.24 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch056` | 0 | 24.56 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch057` | 0 | 23.71 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch058` | 0 | 30.52 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch059` | 0 | 22.23 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch060` | 0 | 23.45 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch061` | 0 | 23.39 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch062` | 0 | 25.18 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch063` | 0 | 22.83 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch064` | 0 | 29.62 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch065` | 0 | 23.71 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch066` | 0 | 20.95 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch067` | 0 | 21.97 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch068` | 0 | 21.13 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch069` | 0 | 25.51 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch070` | 0 | 26.95 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch071` | 0 | 22.55 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch072` | 0 | 23.29 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch073` | 0 | 23.29 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch074` | 0 | 20.24 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch075` | 0 | 21.34 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch076` | 0 | 21.13 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch077` | 0 | 18.97 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch078` | 0 | 24.77 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch079` | 0 | 20.66 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch080` | 0 | 19.22 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch081` | 0 | 21.45 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch082` | 0 | 22.80 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch083` | 0 | 22.26 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch084` | 0 | 19.53 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch085` | 0 | 19.47 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch086` | 0 | 21.37 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch087` | 0 | 20.17 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch088` | 0 | 23.02 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch089` | 0 | 22.10 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch090` | 0 | 23.11 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch091` | 0 | 22.05 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch092` | 0 | 22.23 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch093` | 0 | 26.13 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch094` | 0 | 23.09 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch095` | 0 | 23.10 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch096` | 0 | 24.01 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch097` | 0 | 32.26 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch098` | 0 | 28.44 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch099` | 0 | 21.81 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch100` | 0 | 21.04 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch101` | 0 | 22.24 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch102` | 0 | 28.96 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch103` | 0 | 20.12 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch104` | 0 | 28.49 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch105` | 0 | 29.88 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch106` | 0 | 23.59 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch107` | 0 | 30.57 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch108` | 0 | 25.19 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch109` | 0 | 26.57 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch110` | 0 | 21.23 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch111` | 0 | 22.96 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch112` | 0 | 22.26 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch113` | 0 | 24.14 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch114` | 0 | 21.23 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch115` | 0 | 23.01 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch116` | 0 | 19.97 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch117` | 0 | 21.41 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch118` | 0 | 21.93 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch119` | 0 | 22.91 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch120` | 0 | 23.51 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch121` | 0 | 30.88 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch122` | 0 | 43.38 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch123` | 0 | 42.77 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch124` | 0 | 41.59 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch125` | 0 | 36.85 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Twelve.Batch126` | 0 | 14.21 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Order12` | 0 | 2.04 | replayed |
| `MathProofs.Sheehan.EightCutCensus.Result` | 0 | 1.63 | replayed |
| `MathProofs.Sheehan.VertexConnectivity` | 0 | 1.33 | replayed |
| `MathProofs.Sheehan.WeakConnectivity` | 0 | 3.39 | replayed |
| `MathProofs.Sheehan.Main` | 0 | 1.55 | replayed |
| `MathProofs.Sheehan` | 0 | 1.10 | replayed |
| `Mathproofs.Combinatorics.SheehanOddGuardModule` | 0 | 70.90 | replayed |
| `Mathproofs.Combinatorics.SheehanBothFixedMatchings` | 0 | 8.83 | replayed |
| `Mathproofs.Combinatorics.SheehanFixtureConnectivity` | 0 | 14.30 | replayed |

The [standalone audit](lean/SheehanAudit.lean) exited 0. It reports 64 named declarations individually, then uses `Lean.collectAxioms` on every constant name in the scoped module data, including private declarations and generated tables. It rejects any dependency outside the three standard axioms. Its output follows.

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
'Sheehan.EightCutShort.second_of_no_shore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutShort.small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutShort.singleton_of_blue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.represent_in_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.maximal_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.two_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.partition_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.align' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.odd_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.split_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.three_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.verify_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.exhaustive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.order6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.order7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.order8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.order9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.order10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.exclude' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.row_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.cover_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.Aligned.doubled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.Aligned.block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.refuted_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.approveParts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.Parallel.confirmed_of_checks' depends on axioms: [propext, Quot.sound]
'Sheehan.EightCutCensus.Parallel.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.order11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.order12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.no_short_shore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sheehan.EightCutCensus.short_shore' depends on axioms: [propext, Classical.choice, Quot.sound]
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
MathProofs.Sheehan.EightCutShort 107
MathProofs.Sheehan.EightCutCensus.Frame 39
MathProofs.Sheehan.EightCutCensus.Paths 38
MathProofs.Sheehan.EightCutCensus.Literal 34
MathProofs.Sheehan.EightCutCensus.Closure 26
MathProofs.Sheehan.EightCutCensus.Certificate 126
MathProofs.Sheehan.EightCutCensus.Packed 8
MathProofs.Sheehan.EightCutCensus.Symmetry 26
MathProofs.Sheehan.EightCutCensus.Search 90
MathProofs.Sheehan.EightCutCensus.Order6 9
MathProofs.Sheehan.EightCutCensus.Order7 18
MathProofs.Sheehan.EightCutCensus.Order8 47
MathProofs.Sheehan.EightCutCensus.Order9 377
MathProofs.Sheehan.EightCutCensus.Ten.Batch00 142
MathProofs.Sheehan.EightCutCensus.Ten.Batch01 43
MathProofs.Sheehan.EightCutCensus.Ten.Batch02 40
MathProofs.Sheehan.EightCutCensus.Ten.Batch03 214
MathProofs.Sheehan.EightCutCensus.Ten.Batch04 43
MathProofs.Sheehan.EightCutCensus.Ten.Batch05 223
MathProofs.Sheehan.EightCutCensus.Ten.Batch06 220
MathProofs.Sheehan.EightCutCensus.Ten.Batch07 181
MathProofs.Sheehan.EightCutCensus.Ten.Batch08 127
MathProofs.Sheehan.EightCutCensus.Ten.Batch09 124
MathProofs.Sheehan.EightCutCensus.Ten.Batch10 37
MathProofs.Sheehan.EightCutCensus.Ten.Batch11 34
MathProofs.Sheehan.EightCutCensus.Ten.Batch12 139
MathProofs.Sheehan.EightCutCensus.Ten.Batch13 256
MathProofs.Sheehan.EightCutCensus.Ten.Batch14 136
MathProofs.Sheehan.EightCutCensus.Ten.Batch15 199
MathProofs.Sheehan.EightCutCensus.Ten.Batch16 160
MathProofs.Sheehan.EightCutCensus.Ten.Batch17 103
MathProofs.Sheehan.EightCutCensus.Ten.Batch18 88
MathProofs.Sheehan.EightCutCensus.Ten.Batch19 70
MathProofs.Sheehan.EightCutCensus.Ten.Batch20 127
MathProofs.Sheehan.EightCutCensus.Ten.Batch21 136
MathProofs.Sheehan.EightCutCensus.Ten.Batch22 196
MathProofs.Sheehan.EightCutCensus.Ten.Batch23 76
MathProofs.Sheehan.EightCutCensus.Ten.Batch24 118
MathProofs.Sheehan.EightCutCensus.Ten.Batch25 100
MathProofs.Sheehan.EightCutCensus.Ten.Batch26 217
MathProofs.Sheehan.EightCutCensus.Ten.Batch27 55
MathProofs.Sheehan.EightCutCensus.Ten.Batch28 139
MathProofs.Sheehan.EightCutCensus.Ten.Batch29 67
MathProofs.Sheehan.EightCutCensus.Ten.Batch30 46
MathProofs.Sheehan.EightCutCensus.Ten.Batch31 202
MathProofs.Sheehan.EightCutCensus.Ten.Batch32 49
MathProofs.Sheehan.EightCutCensus.Ten.Batch33 106
MathProofs.Sheehan.EightCutCensus.Ten.Batch34 58
MathProofs.Sheehan.EightCutCensus.Ten.Batch35 205
MathProofs.Sheehan.EightCutCensus.Ten.Batch36 43
MathProofs.Sheehan.EightCutCensus.Ten.Batch37 181
MathProofs.Sheehan.EightCutCensus.Ten.Batch38 193
MathProofs.Sheehan.EightCutCensus.Ten.Batch39 16
MathProofs.Sheehan.EightCutCensus.Ten.Batch40 85
MathProofs.Sheehan.EightCutCensus.Ten.Batch41 70
MathProofs.Sheehan.EightCutCensus.Ten.Batch42 112
MathProofs.Sheehan.EightCutCensus.Ten.Batch43 69
MathProofs.Sheehan.EightCutCensus.Ten.Batch44 141
MathProofs.Sheehan.EightCutCensus.Ten.Batch45 139
MathProofs.Sheehan.EightCutCensus.Ten.Batch46 133
MathProofs.Sheehan.EightCutCensus.Order10 137
MathProofs.Sheehan.EightCutCensus.Parallel.Bits 56
MathProofs.Sheehan.EightCutCensus.Parallel.Interval 61
MathProofs.Sheehan.EightCutCensus.Parallel.Range 16
MathProofs.Sheehan.EightCutCensus.Parallel.Prune 35
MathProofs.Sheehan.EightCutCensus.Parallel.Cover 32
MathProofs.Sheehan.EightCutCensus.Parallel.Pool 57
MathProofs.Sheehan.EightCutCensus.Parallel.Block 24
MathProofs.Sheehan.EightCutCensus.Parallel.Check 42
MathProofs.Sheehan.EightCutCensus.Parallel.Data 3
MathProofs.Sheehan.EightCutCensus.Parallel.Decode 8
MathProofs.Sheehan.EightCutCensus.Eleven.Batch000 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch001 17
MathProofs.Sheehan.EightCutCensus.Eleven.Batch002 20
MathProofs.Sheehan.EightCutCensus.Eleven.Batch003 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch004 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch005 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch006 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch007 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch008 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch009 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch010 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch011 12
MathProofs.Sheehan.EightCutCensus.Eleven.Batch012 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch013 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch014 16
MathProofs.Sheehan.EightCutCensus.Eleven.Batch015 21
MathProofs.Sheehan.EightCutCensus.Order11 3
MathProofs.Sheehan.EightCutCensus.Twelve.Batch000 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch001 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch002 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch003 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch004 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch005 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch006 19
MathProofs.Sheehan.EightCutCensus.Twelve.Batch007 18
MathProofs.Sheehan.EightCutCensus.Twelve.Batch008 22
MathProofs.Sheehan.EightCutCensus.Twelve.Batch009 25
MathProofs.Sheehan.EightCutCensus.Twelve.Batch010 19
MathProofs.Sheehan.EightCutCensus.Twelve.Batch011 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch012 18
MathProofs.Sheehan.EightCutCensus.Twelve.Batch013 22
MathProofs.Sheehan.EightCutCensus.Twelve.Batch014 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch015 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch016 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch017 20
MathProofs.Sheehan.EightCutCensus.Twelve.Batch018 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch019 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch020 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch021 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch022 23
MathProofs.Sheehan.EightCutCensus.Twelve.Batch023 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch024 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch025 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch026 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch027 25
MathProofs.Sheehan.EightCutCensus.Twelve.Batch028 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch029 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch030 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch031 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch032 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch033 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch034 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch035 18
MathProofs.Sheehan.EightCutCensus.Twelve.Batch036 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch037 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch038 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch039 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch040 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch041 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch042 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch043 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch044 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch045 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch046 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch047 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch048 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch049 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch050 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch051 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch052 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch053 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch054 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch055 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch056 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch057 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch058 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch059 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch060 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch061 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch062 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch063 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch064 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch065 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch066 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch067 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch068 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch069 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch070 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch071 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch072 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch073 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch074 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch075 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch076 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch077 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch078 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch079 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch080 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch081 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch082 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch083 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch084 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch085 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch086 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch087 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch088 18
MathProofs.Sheehan.EightCutCensus.Twelve.Batch089 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch090 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch091 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch092 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch093 18
MathProofs.Sheehan.EightCutCensus.Twelve.Batch094 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch095 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch096 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch097 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch098 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch099 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch100 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch101 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch102 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch103 12
MathProofs.Sheehan.EightCutCensus.Twelve.Batch104 18
MathProofs.Sheehan.EightCutCensus.Twelve.Batch105 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch106 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch107 21
MathProofs.Sheehan.EightCutCensus.Twelve.Batch108 19
MathProofs.Sheehan.EightCutCensus.Twelve.Batch109 19
MathProofs.Sheehan.EightCutCensus.Twelve.Batch110 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch111 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch112 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch113 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch114 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch115 17
MathProofs.Sheehan.EightCutCensus.Twelve.Batch116 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch117 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch118 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch119 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch120 16
MathProofs.Sheehan.EightCutCensus.Twelve.Batch121 21
MathProofs.Sheehan.EightCutCensus.Twelve.Batch122 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch123 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch124 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch125 26
MathProofs.Sheehan.EightCutCensus.Twelve.Batch126 12
MathProofs.Sheehan.EightCutCensus.Order12 3
MathProofs.Sheehan.EightCutCensus.Result 3
MathProofs.Sheehan.VertexConnectivity 12
MathProofs.Sheehan.WeakConnectivity 35
MathProofs.Sheehan.Main 13
MathProofs.Sheehan 0
Mathproofs.Combinatorics.SheehanOddGuardModule 7
Mathproofs.Combinatorics.SheehanBothFixedMatchings 25
Mathproofs.Combinatorics.SheehanFixtureConnectivity 23
MODULES=250 DECLARATIONS=16025 NONSTANDARD=0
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
git_no_hooks diff --quiet d2c4e335c5cb7aaeb5fa05dd733afc9d1d5112b4 HEAD -- lean/MathProofs/Sheehan lean/MathProofs/Sheehan.lean lean/SheehanAudit.lean 'lean/Mathproofs/Combinatorics/Sheehan*.lean' lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
git_no_hooks diff --quiet f79c90d1ba8ab2408a29194c3a49c20a96e96cd4 HEAD -- preprints/sheehan-hamilton-switching-cuts/paper.{tex,pdf}
git_no_hooks diff --check da5b02b57332d8bb6ef0ba17f49e68acb5c378a1 HEAD -- lean CONTENTS.md preprints/sheehan-hamilton-switching-cuts VERIFY-149.md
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
pdftoppm -scale-to 700 -png "$P/paper.pdf" "$S/tex/last"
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

I built the PDF twice in separate directories with three successful passes in each. Comparison, metadata, text extraction, rasterization and hash checks exited 0. Both results matched the checked-in PDF. The 12 pages use 18 embedded Type 1 fonts. The final pass reported 12 underfull boxes, no overfull boxes and no unresolved references. Lean checked all 150 distinct names from 159 references in the paper with exit 0.

```text
fd5431f3189c41a4d7eaf9fc1873ad9a1bd169703bc41e18f72660faca2bd2fd  preprints/sheehan-hamilton-switching-cuts/paper.tex
7786ace4c213e644203e169208af47f9f2a130bfc651cd4473891569f6937bc4  preprints/sheehan-hamilton-switching-cuts/paper.pdf
```
