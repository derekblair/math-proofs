# Verification of PR #167 · Consecutive powerful numbers

**PASS for the full directional bound.** Lean proves that no positive 2-full $n\le10^{27}$ is followed by a 3-full $n+1$. This includes the previous residual range of 3,448,898,007 candidates. Lean also proves the original closed Boolean true. The [restricted Pell argument](#the-pell-count-correction) still uses two explicit classical hypotheses for its all-height conclusion.

[Paper](preprints/erdos366/paper.pdf) · [TeX](preprints/erdos366/paper.tex) · [Lean](lean/MathProofs/Erdos366/Main.lean) · [Proof map](lean/docs/erdos366.md) · [Independent arithmetic](preprints/erdos366/checks/)

## Direction and endpoints

For each **positive** $n$ up to and including $10^{27}$, the assertion excludes the simultaneous conditions that $p^2$ divides $n$ for every prime divisor $p$ of $n$ and that $q^3$ divides $n+1$ for every prime divisor $q$ of $n+1$. The order matters. The reversed pairs $(8,9)$ and $(12167,12168)$ are controls in Lean and in the independent checks.

The [dossier](research/erdos366-consecutive-three-full/directional-10e27/README.md) sets the main sweep's bound on $m=n+1$. For the last successor $10^{27}+1$, 7 divides it and 343 does not. Lean handles this separately. The analogous primes at $10^{15}$, $10^{23}$ and $10^{26}$ are 7, 11 and 101. The directional exclusion implies the two-3-full exclusion, including the stated smaller range where the **larger** member is at most $10^{26}$. The unrestricted [question](https://www.erdosproblems.com/366) is open. [PR #139](https://github.com/derekblair/math-proofs/pull/139) already reports an overlapping band and a higher one.

The canonical count uses $m=a^3 b^4 c^5$ with $a,b,c>0$, squarefree $b,c$ and coprime $b,c$. There is no restriction on common primes between $a$ and $bc$. An independent calculation in [canonical.py](preprints/erdos366/checks/canonical.py) sums exact integer cube roots with both bounding inequalities checked. For each row, removing $m=1$ gives the last column.

| Bound on $m$ | Kernels | All upper members | Positive candidates |
| --- | ---: | ---: | ---: |
| $10^7$ | 76 | 713 | 712 |
| $10^{15}$ | 8,725 | 434,572 | 434,571 |
| $10^{23}$ | 925,326 | 213,028,539 | 213,028,538 |
| $10^{26}$ | 5,259,863 | 2,144,335,391 | 2,144,335,390 |
| $10^{27}$ | 9,380,000 | 4,626,664,451 | 4,626,664,450 |

### The unconditional theorem

In the `Erdos366` namespace, [Extended](lean/MathProofs/Erdos366/Extended.lean) provides these closed results.

```lean
#check exclusion27        -- Exclusion (10 ^ 27)
#check sweep27_verified   -- sweep27 = true
#check remaining_verified -- Remaining
#check directional27      -- ∀ n, 0 < n → n ≤ 10 ^ 27 → Full 2 n → ¬Full 3 (n + 1)
```

The [original search](lean/MathProofs/Erdos366/Directional.lean) and the new computation have different evaluation orders. The bridge is the theorem `sweep27_iff : sweep27 = true ↔ Exclusion (10 ^ 27)`. The proof first derives the exclusion from the cover and the last successor. The reverse implication then certifies the original Boolean. No hypothesis about a search result remains. The theorem `both_three_27` weakens the assumption on the smaller 3-full member to 2-full and applies `directional27`.

### How the full sweep is certified

1. [Streams](lean/MathProofs/Erdos366/Streams.lean) tests $A a^3-1$ in groups of 16. It first takes a gcd using the primes through 2,000. If the square of this gcd fails to divide $n$, a prime occurs just once. For survivors let $g$ be the gcd with the product of primes through 251,189. This cutoff works since $251189^5\ge10^{27}$. After verifying $g^2\mid n$, compute $n/\gcd(n,g^{90})$. Every exponent is below 90. The residual has at most four prime factors with multiplicity and is 2-full exactly when it is a square or cube. Verified residue masks and bisection decide these two tests.
2. [Boxes](lean/MathProofs/Erdos366/Boxes.lean) uses half-open intervals in $a,b,c$. An upper endpoint of zero denotes infinity. On each axis either the tested width reaches the endpoint or the first omitted point at the two other minimum coordinates already exceeds $10^{27}$. Height is monotone, so three comparisons prove coverage. The [coordinate table](lean/MathProofs/Erdos366/Limit.lean) through 2,500 suffices for the squarefreeness tests since $b,c\le2500^2$. The kernel also checks coprimality.
3. The [partition generator](preprints/erdos366/checks/partition.py) chooses boundaries and emits proof terms. Its cost estimates and squarefreeness heuristic affect the layout only. It computes no predecessor verdict. The [notation](lean/MathProofs/Erdos366/Runs.lean) expands long rows into contiguous runs with an individual `decide +kernel` proof for every box. These are joined by applications of the cut lemmas.
4. The 281 regions cover the pure-cube row separately and use 290,498 box checks for the rest. A count of the interval endpoints gives 3,630,570,668 predecessor tests, of which 3,906,217 lie past the height boundary. This leaves 3,626,664,451 noncube candidates. No individual box sends more than 16,384 indices to the predecessor test. [Cover](lean/MathProofs/Erdos366/Cover.lean) combines every region to obtain `Cell 1 1 1 0 0 0`. Its coverage proof uses neither these counts nor an external hit list.
5. The last upper member $10^{27}+1$ is excluded by `endpoint27`. The theorem `exclusion23` now follows by monotonicity. The original 44 intervals through $10^{15}$ remain an independent regression theorem.

### Perfect powers through the target height

- For cubes, [Cubes](lean/MathProofs/Erdos366/Cubes.lean) proves that a squarefull predecessor forces $x-1=t v^3 u^2$ with $t=1$ or $3$. The test for $(x^2+x+1)/\gcd(x-1,3)$ covers 126,161 triples in 14 intervals. This includes every $2\le x\le10^9$.
- For squares, [Squares](lean/MathProofs/Erdos366/Squares.lean) writes the square root as $x=v^3u^2$ with $v$ squarefree. Every common prime factor of $x-1$ and $x+1$ equals 2. A squarefull predecessor thus requires both $4(x-1)$ and $4(x+1)$ to be squarefull. For $v=1$, the fourth-power factorization reduces the check to 9,794 triples. For $v\ge2$, 347 intervals cover 6,550,655 admissible pairs, with 6,629,808 tests after rounding the ranges outwards.
- [HighPowers](lean/MathProofs/Erdos366/HighPowers.lean) handles $5\le k\le89$ directly and rules out larger exponents by height. There are 294,974 pairs of bases and exponents in this scan, including repeated values of $m$. [PrimeTable](lean/MathProofs/Erdos366/PrimeTable.lean) proves the identity of the full primorial with a product of 16 consecutive sieve blocks and the starting primorial through 2,000.

### Accounting for the previous gap

The old residual statement excluded perfect powers and restricted the smaller member to $10^{23}<n<10^{27}$. The following counts are independent arithmetic. No count or enumeration log enters the Lean proofs. The columns are disjoint and omit $m=1$.

| Bound on $m$ | Cubes | Further 3-full squares | Other perfect powers | 3-full outside all powers |
| --- | ---: | ---: | ---: | ---: |
| $10^{23}$ | 46,415,887 | 1,205,163 | 41,670 | 165,365,818 |
| $10^{27}$ | 999,999,999 | 12,142,446 | 258,180 | 3,614,263,825 |
| Difference | 953,584,112 | 10,937,283 | 216,510 | **3,448,898,007** |

In the canonical form a square has $a=ct^2$ because $c$ is squarefree. For a row ending at $a=L$ this contributes $\lfloor\sqrt{L/c}\rfloor$ squares. Subtract the sixth powers to avoid duplicating cubes. To count the other powers, compute the number $E_d$ of integers greater than one with maximal exponent $d$, in descending order from $\lfloor\log_2 X\rfloor$. Then $E_d=\lfloor X^{1/d}\rfloor-1-\sum_{j\ge2} E_{jd}$. Sum the terms with $d\ge5$ coprime to 6. A separate count of squarefull roots and direct enumeration of prime-exponent powers above 3 gave the same totals.

## Independent external arithmetic

The new [census.cpp](preprints/erdos366/checks/census.cpp) enumerates squarefree $b$ first and splits each $a$ stream into jobs of at most 131,072 consecutive indices. The wheel rejects valuation one at any prime through 97. Surviving leaves go into product trees of size 4,096, with unit padding. The prime product includes the wheel primes, so the same stripping procedure handles every prime at most $B$. A nontrivial gcd must have its square dividing the predecessor. After dividing by this square, repeated gcd divisions remove any further powers. A residual at most $B^5$ with all prime factors larger than $B$ has at most four prime factors with multiplicity. The square-or-cube test is then exact. The height $10^{26}$ is a subtotal with the same safe larger cutoff.

The linear factors generate the separate cubic and quartic searches. Those searches form only quadratic residuals bounded by $10^{28}+10^{14}+1$. The largest one-past product in the main enumeration is at most eight times the height. These bounds fit unsigned 128-bit integers. Products of multiple leaves and the prime tables use GMP. The code does not construct $x^3$ or $x^4$ at $x=10^{14}$.

### Results of the new replay

All five runs completed on 14 December 2026. The six-thread main run took 8 minutes 46.492 seconds of wall time on this machine. For the power slices, the wheel acts on the stripped quadratic after the linear tests. The reverse control tests $m+1$ for every 3-full $m$ through the stated bound, including $m=1$.

| Search | Tested | After wheel | Hits |
| --- | ---: | ---: | ---: |
| Forward control to $10^7$ | 712 | 185 | 0 |
| Reverse control to $10^7$ | 713 | 167 | 2 |
| Fourth powers, $2\le x\le10^{14}$ | 44 | 14 | 0 |
| Cubes, $2\le x\le10^{14}$ | 28,659,687 | 13,137,855 | 0 |
| General forward to $10^{26}$ | 2,144,335,390 | 623,140,593 | 0 |
| General forward to $10^{27}$ | 4,626,664,450 | 1,345,050,485 | 0 |

The reverse outputs 9 and 12,168 give exactly the controls above. The fourth-power run first generated 8,010,922 distinct odd powerful numbers. The linear tests left seven even and 37 odd values of $x$. For the full directional replay there were 9,380,000 kernels, split into 9,411,106 jobs. The two main candidate totals differ by 2,482,329,060. No finite output is imported as a proof in Lean.

### Fixed coefficients

The [local theorem](lean/MathProofs/Erdos366/Local.lean) characterizes solvability of $A v^3=B u^2+1$ modulo every positive integer. The proof at primes away from $6AB$ uses a sum over a finite field. The lifts and Chinese remainder argument are included. For $A=b^4 c^5$, $B=d^3$ with pairwise coprime squarefree $b,c,d$, $A$ at most $10^9$ and $d$ at most 2,000, [coefficients.py](preprints/erdos366/checks/coefficients.py) independently counted 249 choices of $A$, 1,215 choices of $d$, 211,189 coprime pairs, 181,052 obstructions, and 30,137 locally soluble pairs. All nine blocks of the formal census also matched independent subtotals for both admissible and soluble pairs. The independent calculation tests moduli 8 and 9 directly and enumerates residue images at the remaining coefficient primes. A locally soluble pair need not give a global integer solution.

### The Pell count correction

For $x^3-1=d^3u^2$ the Pell test assumes **also** $x^2+x+1=3z^2$. Write $C_k+W_k\sqrt3=(2+\sqrt3)^k$. For each squarefree $1\le d\le10000$, take the divisors $e>1$ of twice the product of prime factors of $d$ congruent to 1 modulo 3. The union contains **1,875** distinct inputs. The [archived log](research/erdos366-consecutive-three-full/kernel-Pell/pell-replay.log) records a cache size. Before the census the original program called the same function on the 607 squarefree inputs from 2 to 999, of which 447 are outside the union. Hence the cache had $1875+447=2322$ entries.

Lean proves the counts of 6,083 coefficients, 1,875 relevant inputs and 2,322 combined inputs separately. The proof in [PellCount](lean/MathProofs/Erdos366/PellCount.lean) checks period witnesses by binary powering. For each relevant $e>2$ it verifies that $e$ divides $W_m$ but $e^3$ does not divide $8W_m$ for a suitable $m$. The all-height exclusion `PellCheck.no_pell_solution` takes the two exact classical inputs from [Bennett and Walsh, Theorems 1.1 and 1.2](https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf) as explicit hypotheses. A standard axiom list for a conditional theorem leaves its hypotheses in force.

The independent calculation uses 2,334,020 steps of the recurrence modulo $e$, stopping at a zero or return to the initial state. Of 1,875 inputs, 700 have a first zero and the largest first index is 2,493. The only indices with $C_k/e$ square are 1 through 7 for $e=2,7,26,97,362,1351,5042$ in order. Reconstruction gives no solution for $x\ge2$. This calculation uses no prime-rank implementation from the dossier.

### Other scope

The two-kernel continued-fraction check is external. It found 2,692 canonical kernels up to $10^{13}$, 2,122,124 coprime pairs and 527,326 surviving both-sign modular tests. No surviving pair gives consecutive 3-full integers up to $10^{150}$. Section 6 proves the sufficiency of using one rational approximation of denominator $10^{102}$ for Legendre's criterion.

The [residue module](lean/MathProofs/Erdos366/Residues.lean) proves the two ramified congruence exclusions directly from the displayed factorization and coprimality of its exponents. This verification does not formalize the earlier Nagell, Ljunggren or other classical arguments in the separate [sparse](research/erdos366-sparse-split-primes/PROOF.md) and [power](research/erdos366-power-and-residue-obstructions/power/PROOF.md) notes.

## Provenance and reproduction

The starting head was `3e81b66e223fa55160b1aa53d022e37cd00a7ff4`. The first verification incorporated master `1b5b27b92b65a74729239bc75202a4b1fa0a23c7`. The further formalization started from `7178622db6b3adf4d55882abfa88ac6b59a13c1a` and first merged master `17fa64c155a015b3d83be2738fa33bdbc5b71d82`. The full-range extension started from `fca57aecbd09fc7b17dde4c525c7ae8f4e1338de` and first merged master `379cd50b7e949009bb884ae26d104fb4b3dbe52b`. All 72 entries in the eight checksum manifests were checked at the starting head and again on this branch. The only dossier changes are the [Pell count note](research/erdos366-consecutive-three-full/kernel-Pell/README.md) and its matching checksum. Dossier programs were treated exclusively as data. The following commands concern only the independent verification sources in `preprints/erdos366/checks/`. They require Python 3 with the standard library, a C++20 compiler, OpenMP and the GMP 6 LP64 runtime.

```bash
python3 -I canonical.py
python3 -I partition.py "$WORK/regions"
python3 -I coefficients.py
g++ -std=c++20 -Wall -Wextra -Werror -O3 -fopenmp census.cpp -l:libgmp.so.10 -o "$WORK/census"
export OMP_NUM_THREADS=6 OMP_STACKSIZE=8M
for mode in small reverse quartics cubes main; do
  "$WORK/census" "$mode"
done
```

For optional regeneration, use a fresh destination for `partition.py`. Its 282 files should match `Region01.lean` through `Region281.lean` and `Cover.lean` in the checked-in family. They are already present, so Lean never runs this program.

## Fresh verification at the repository pin

The import closure of `MathProofs.Erdos366.Main` comprises 309 modules and 84,064 lines. The family has Git tree ID `3f390f2ec936b7db588d7c04bd0ae3df9360b041`. The repository umbrella imports that entry point. The build scope is this family, excluding unrelated umbrella imports.

The toolchain was Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The prebuilt dependency workspace matched the checked-in manifest byte for byte.

On 15 December 2026, a fresh build in an empty output directory compiled all 309 modules with `-DwarningAsError=true`. Compilation ran from 01:21:33 to 09:48:54 UTC (8 h 27 min 21 s). This includes all 281 region proofs, their cover, `Extended` and `Main`. The build used no earlier project `.olean` files. The SHA-256 checks for all 309 inputs matched after verification. The source scan found zero occurrences of `sorry`, `admit`, `native_decide` or `axiom` as words.

The audit collected the transitive axioms of **330,297 declarations** across all 309 modules, including private and generated declarations. The result was `nonstandard=0`. Of the 36 explicit `#print axioms` queries, 35 reported `propext`, `Classical.choice` and `Quot.sound`. These include `Boxes.cover`, `exclusion27`, `directional27`, `both_three_27`, `sweep27_verified` and `remaining_verified`. The remaining query, `isPower_iff`, reported only `propext` and `Quot.sound`.

In addition to the full kernel build, a separate `leanchecker` process pinned to CPU 12 replayed **43 modules** successfully. The selection comprised all 28 modules outside the numbered regions and the 15 regions listed below. The last verification step finished at 09:58:03 UTC.

### Build and replay

From `lean/`, put the pinned toolchain on the path. Set `DEPS` to the directory with a matching manifest and prebuilt `.lake/packages` and point `WORK` at a scratch directory on the project volume. Use the audit source below. The following is a serial reproduction. The verification run scheduled at most twelve concurrent module compilations in one locked build. One single-core replay worker checked the selected modules as their imports became available.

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
out=$(mktemp -d "$WORK/erdos366.XXXXXXXX")
mkdir -p "$out/MathProofs/Erdos366"
export TMPDIR="$out" LEAN_PATH="$(lean --print-prefix)/lib/lean"
for p in mathlib batteries aesop Qq importGraph LeanSearchClient plausible proofwidgets; do
  LEAN_PATH="$LEAN_PATH:$packages/$p/.lake/build/lib/lean"
done
LEAN_PATH="$LEAN_PATH:$out"
if grep -El '\b(sorry|admit|native_decide|axiom)\b' MathProofs/Erdos366/*.lean; then exit 1; fi
sha256sum MathProofs/Erdos366/*.lean > "$out/files"
mods=(Full Roots Residual Primes Balanced Fast Normal Scan Directional Closed
      Powers Cubes Streams Squares Boxes PrimeTable Limit Runs Region{01..99} Region{100..281}
      Cover HighPowers Extended Local LocalCount LocalRows Pell PellCount Residues Main)
test "${#mods[@]}" -eq "$(wc -l < "$out/files")"
for m in "${mods[@]}"; do
  guard
  f="MathProofs/Erdos366/$m"
  lean -j1 -DwarningAsError=true -R . -o "$out/$f.olean" "$f.lean"
done
guard
lean -j1 -DwarningAsError=true "$WORK/Audit.lean"
for m in "${mods[@]}"; do
  guard
  case "$m" in
    Region01|Region02|Region31|Region65|Region97|Region126|Region139|Region158|Region183|Region207|Region235|Region256|Region262|Region272|Region281) ;;
    Region*) continue ;;
  esac
  LEAN_NUM_THREADS=1 taskset -c 12 leanchecker -v "MathProofs.Erdos366.$m"
done
sha256sum -c "$out/files"
```

Use this as `$WORK/Audit.lean` for the print queries and transitive dependency audit.

```lean
import MathProofs.Erdos366.Main

#print Erdos366.Full
#print Erdos366.Exclusion
#print Erdos366.sweep27
#check Erdos366.directional_of_sweep
#check Erdos366.exclusion15
#check Erdos366.exclusion23
#check Erdos366.exclusion27
#check Erdos366.directional27
#check Erdos366.both_three_27
#check Erdos366.sweep27_verified
#check Erdos366.remaining_verified
#check Erdos366.cubes27
#check Erdos366.squares27
#check Erdos366.highPowers27
#check Erdos366.perfectPowers27
#print Erdos366.Remaining
#check Erdos366.sweep27_iff_remaining
#check Erdos366.local_iff_everywhere
#check Erdos366.Census.mem_pairs
#check Erdos366.Census.local_census
#check Erdos366.pell_test_iff
#check Erdos366.PellCheck.no_pell_solution
#check Erdos366.ramified_cube_neighbors
#print axioms Erdos366.sweep27_iff
#print axioms Erdos366.directional_of_sweep
#print axioms Erdos366.exclusion15
#print axioms Erdos366.exclusion23
#print axioms Erdos366.exclusion27
#print axioms Erdos366.directional27
#print axioms Erdos366.both_three_27
#print axioms Erdos366.sweep27_verified
#print axioms Erdos366.remaining_verified
#print axioms Erdos366.Boxes.cover
#print axioms Erdos366.cubes27
#print axioms Erdos366.squares27
#print axioms Erdos366.highPowers27
#print axioms Erdos366.perfectPowers27
#print axioms Erdos366.primeTable_eq
#print axioms Erdos366.Boxes.checked
#print axioms Erdos366.stream_spec
#print axioms Erdos366.sweep27_iff_remaining
#print axioms Erdos366.both_three_26_of_sweep
#print axioms Erdos366.reverse_controls
#print axioms Erdos366.full_three_iff
#print axioms Erdos366.normal_three_unique
#print axioms Erdos366.classifier_10pow27
#print axioms Erdos366.band_iff
#print axioms Erdos366.isPower_iff
#print axioms Erdos366.local_iff_everywhere
#print axioms Erdos366.Census.local_census
#print axioms Erdos366.pell_reduction
#print axioms Erdos366.pell_test_iff
#print axioms Erdos366.PellCheck.no_pell_solution
#print axioms Erdos366.PellCheck.relevant_count
#print axioms Erdos366.PellCheck.squarefree_count
#print axioms Erdos366.PellCheck.warmed_count
#print axioms Erdos366.ramified_cube_neighbors
#print axioms Erdos366.full_cube_iff
#print axioms Erdos366.full_fourth_iff

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`MathProofs.Erdos366).isPrefixOf mod then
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

The committed PDF has eight A4 pages. Two isolated renders with plain pdfTeX produced identical bytes. Both used `SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1 pdftex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex`. The log had no overfull boxes or missing characters. All eight pages were inspected after rendering.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/erdos366/paper.tex) | `13a6b58df20b356a91ed149ce38bb1cf07f73202c59dda07a5dac1671cf70e49` |
| [paper.pdf](preprints/erdos366/paper.pdf) | `35b4f0dc7633ea041ea1e3e78839a0f75ba7442ee4a7714ec216721e012f4756` |
