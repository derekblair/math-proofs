# Verification of PR #164 · Exact hypercube families

**PASS.** The weighted and prescribed-star families hold as stated. Lean proves both headline theorems unconditionally at the repository pin. All 16 modules passed the fresh warning-as-error build and kernel replay.

[Paper](preprints/cube-exact-parity-families/paper.pdf) · [TeX](preprints/cube-exact-parity-families/paper.tex) · [Lean](lean/MathProofs/CubeParity/Main.lean) · [Proof map](lean/docs/cube-parity.md)

## Claims checked

The original [weighted](research/cube-exact-parity-families/FAMILY.md) and [prescribed-star](research/cube-exact-parity-families/STAR-FAMILY.md) statements at `4802be30db375cff6deb23599a538c90ad9c020f` hold. The branch first incorporated master `210af353f3d165c5b15d45dde1bf2db48818f9df` and then `9a576cbcf7cecf471158dbcfb8d35a0f90969c01` after PR #156 landed. The second update preserved the checked Lean subtree, pins and paper byte for byte. The original dossier is unchanged. The Lean subtree at `lean/MathProofs/CubeParity` has Git tree ID `6e0dfd2eee1bd91493345fcd1876de1ea1c89d8b`.

**Weighted dimensions.** Let $r=d2^k$ with $k\ge3$, $d\ge1$ and let $1\le a\le3\cdot2^{k-3}$ or $a=2^k-1$. For $\varepsilon\in\{-1,1\}$, put $n=r^2+1+2\varepsilon da$ and $\mu=r+\varepsilon da/r$. The theorem `CubeParity.headline` proves the four attained extrema in `Values`.

| Domain | Extremum |
| --- | --- |
| Fully frustrated signings of $Q_n$ | Minimum negative count $F_n=(n-\mu)2^{n-2}$ |
| Both colours square-free in $Q_n$ | Maximum positive count $B_n=(n+\mu)2^{n-2}$ |
| Fully frustrated signings of $Q_n$ | Maximum mean signed degree $\mu$ |
| Prescribed stars in $Q_{n+1}$ | Maximum positive count $S_{n+1}=2B_n$ |

The oddness restriction on $d$ in the dossier can be dropped. After scaling, any common divisor divides both $d$ and $da+\varepsilon$, hence divides one. The exceptional decrement $d=a=1$, $\varepsilon=-1$ deletes a zero-weight step. The Hamming endpoint uses an actual code built from the nonzero binary columns. The proof constructs the pointwise lifting it uses from signed involutions. It imports no lifting, synthesis or code-existence hypothesis from [Wang v1](https://arxiv.org/abs/2611.14906v1).

**Prescribed stars.** For every odd $N\ge1$, `star_even` proves existence of the leaf minimum and $S_{N+1}=2(N2^{N-1}-F_N)$. This determines the star maximum in terms of $F_N$ even when its numerical value is unknown. For $r\ge5$, `exact_two` and `star_of_mean` also give the optimum for leaf signings attaining the opposite-parity moment bound. Here every maximizer has zero positive center edges. The unconditional families include

- $S_{r^2+2}=(r^2+r+1)2^{r^2}$ for all $r\ge5$ by `star_square_plus_one`.
- $S_{4^j+1}=(4^j+2^j)2^{4^j-1}$ for all $j\ge1$ by `star_power_four`.

The second-moment bound uses the absence of **both** monochromatic patterns. The star estimate uses the prescribed parities. Neither gives an unrestricted upper bound for Erdős #86. No historical priority is claimed.

## Independent checks on the four small weighted cubes

The four named Lean theorems prove the final unweighted extrema. The last two columns below are supplementary weighted counts, checked separately with integer arithmetic.

| Lean theorem | $F_n$ | $B_n$ | $\mu$ | Field 7 | Field 9 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `dimension_51` | $351\cdot2^{46}$ | $465\cdot2^{46}$ | $57/8$ | 61,440 | 4,096 |
| `dimension_63` | $441\cdot2^{58}$ | $567\cdot2^{58}$ | $63/8$ | 288 | 224 |
| `dimension_67` | $471\cdot2^{62}$ | $601\cdot2^{62}$ | $65/8$ | 448 | 576 |
| `dimension_79` | $561\cdot2^{74}$ | $703\cdot2^{74}$ | $71/8$ | 4,096 | 61,440 |

All 16 entries of the [dossier checksum list](research/cube-exact-parity-families/SHA256SUMS) matched. The dossier programs were treated as data. An independent calculation read the sign masks for 63 and 67 from [CONTROL.json](research/cube-exact-parity-families/CONTROL.json). For 51 and 79 it reconstructed all 65,536 spin entries from the syndrome, then compared the results with [HAMMING-CONTROL.json](research/cube-exact-parity-families/HAMMING-CONTROL.json).

To reproduce the calculation, number bits from zero. For the Hamming spin let $b$ be bit zero and $y$ the other fifteen bits. XOR the one-based positions selected by $y$. If the result $s$ is zero use spin $(-1)^b$. Otherwise use $(-1)$ raised to the count of selected positions strictly less than $s$. In each weighted cube visit every edge $x,x^i$ with $x_i=0$ once. Add $w_i(-1)^{\sum_{j<i}x_j}f(x)f(x^i)$ to the fields at both endpoints. Summing each histogram gives the weighted vertex count. Its mean and the two edge counts obtained from that mean agree exactly with the table. No enumeration of the full unweighted cubes is required.

## Build scope

The 16 modules under `lean/MathProofs/CubeParity/` form the full local import closure of `MathProofs.CubeParity.Main`. The repository umbrella `lean/Mathproofs.lean` imports this entry point. The scoped checks use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` from the checked-in manifest. The fresh build on 14 December 2026 used a matching prebuilt dependency cache, checked against the manifest and Mathlib commit. All 16 family modules (2,186 source lines) compiled with warnings as errors from an empty project output directory. No previous project artifacts, dossier files or other local proof libraries were on the Lean search path. The scope excludes unrelated modules imported by the repository umbrella.

The source scan found zero occurrences of `sorry`, `admit` or `native_decide` and no added axioms. All 15 explicit `#print axioms` queries below returned exactly `[propext, Classical.choice, Quot.sound]`. The full `collectAxioms` sweep covered **448 declarations** with **zero nonstandard dependencies**. The build ran under the shared lock with disk checks before compilation and replay.

The pinned `leanchecker` replayed the new declarations of all 16 modules against their imports on CPU 12 only and exited 0. Its verbose module list matched the build closure exactly. All 16 source SHA-256 checks were unchanged at the end of replay. The fresh run lasted from 00:47:31 to 00:48:53 UTC and also reproduced the committed PDF from the isolated TeX source.

### Reproduction

With the pinned toolchain on `PATH`, run from `lean/`. Set `DEPS` to the matching Lean workspace with built dependencies in `.lake/packages` and `WORK` to the scratch directory on the project volume. The build uses an empty output directory as its only project search path.

```bash
set -euo pipefail
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
exec 9>/tmp/dominic-lean-build.lock
flock 9
guard() {
  df -h / "$WORK"
  for vol in / "$WORK"; do
    test "$(df -B1 --output=avail "$vol" | tail -1)" -gt 112742891520
  done
}
guard
lean --version
cmp lake-manifest.json "$DEPS/lake-manifest.json"
packages="$DEPS/.lake/packages"
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
out=$(mktemp -d "$WORK/cube-parity.XXXXXXXX")
mkdir -p "$out/MathProofs/CubeParity"
export TMPDIR="$out" LEAN_PATH="$(lean --print-prefix)/lib/lean"
for p in mathlib batteries aesop Qq importGraph LeanSearchClient plausible proofwidgets; do
  LEAN_PATH="$LEAN_PATH:$packages/$p/.lake/build/lib/lean"
done
LEAN_PATH="$LEAN_PATH:$out"
for m in Core Refines Axis Block Pullback Weights Lift Moment Hamming Seeds Perturb \
         Star Maxima Bounds Families Main; do
  guard
  f="MathProofs/CubeParity/$m"
  lean -j2 -DwarningAsError=true -R . -o "$out/$f.olean" "$f.lean"
done
guard
LEAN_NUM_THREADS=1 taskset -c 12 leanchecker -v MathProofs.CubeParity
```

Run the following audit as a separate scratch Lean file with the same environment and `lean -j2 -DwarningAsError=true`. It checks all declarations of the imported modules, including generated and private names.

```lean
import MathProofs.CubeParity.Main

#print CubeParity.Values
#print CubeParity.Exact
#check CubeParity.headline
#check CubeParity.star_even
#check CubeParity.exact_two
#check CubeParity.star_square_plus_one
#check CubeParity.star_power_four
#print axioms CubeParity.headline
#print axioms CubeParity.weighted_family
#print axioms CubeParity.star_even
#print axioms CubeParity.star_of_mean
#print axioms CubeParity.exact_two
#print axioms CubeParity.star_square_plus_one
#print axioms CubeParity.star_power_four
#print axioms CubeParity.dimension_51
#print axioms CubeParity.dimension_63
#print axioms CubeParity.dimension_67
#print axioms CubeParity.dimension_79
#print axioms CubeParity.Realizes.lift
#print axioms CubeParity.hamming_seed
#print axioms CubeParity.synthesize
#print axioms CubeParity.StarSigning.two_field_loss

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`MathProofs.CubeParity).isPrefixOf mod then
      IO.println s!"{mod} {md.constNames.size}"
      for nm in md.constNames do
        n := n + 1
        let ax ← collectAxioms nm
        for a in ax do
          unless std.contains a do
            bad := bad + 1
            IO.println s!"NONSTANDARD {nm}: {a}"
  IO.println s!"swept {n} declarations, nonstandard={bad}"
```

## Paper

Plain pdfTeX 1.40.28, TeX Live 2025/Debian, produced **6 pages**. Two renders matched byte for byte. The log had no overfull boxes, missing characters or warnings. All fonts are embedded and the rendered pages were inspected. [Reproduction command](preprints/cube-exact-parity-families/README.md#rebuilding-the-pdf).

| Artifact | SHA-256 |
| --- | --- |
| `paper.tex` | `fac3aede01b10767772d8552cba76549e3dc66bf61162c92a805db3fa1e68263` |
| `paper.pdf` | `1c2271de929642eb669c5e9b4309503b481df08afc8617d0afe18bca6c60999e` |
