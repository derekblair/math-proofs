# Verification of PR #167 · Consecutive powerful numbers

**PARTIAL.** The independent external replay found zero hits among 4,626,664,450 positive candidates through $10^{27}$. The full directional assertion is equivalent in Lean to `Erdos366.sweep27 = true`. Its kernel evaluation is open. The same method gives an unconditional theorem through $10^{15}$. The [Pell multiplier count](#the-pell-count-correction) needs a correction from 2,322 to **1,875**. This changes no exclusion.

[Paper](preprints/erdos366/paper.pdf) · [TeX](preprints/erdos366/paper.tex) · [Lean](lean/MathProofs/Erdos366/Main.lean) · [Proof map](lean/docs/erdos366.md) · [Independent arithmetic](preprints/erdos366/checks/)

## Pending verification of the extension

The [extension](lean/MathProofs/Erdos366/Extended.lean) targets an inclusive $10^{23}$ bound and every 3-full perfect-power successor through $10^{27}$. Its full fresh build, replay and axiom audit are pending. The completed verification below refers to the earlier scope.

The [33 regions](lean/MathProofs/Erdos366/Cover.lean) use 16,530 closed [box checks](lean/MathProofs/Erdos366/Boxes.lean) and a [separate cube argument](lean/MathProofs/Erdos366/Cubes.lean). The [partition generator](preprints/erdos366/checks/partition.py) produces the boundaries without computing any predecessor verdict. Separate checks treat [3-full squares](lean/MathProofs/Erdos366/Squares.lean) and [higher powers](lean/MathProofs/Erdos366/HighPowers.lean). The [independent count](preprints/erdos366/checks/canonical.py) gives 3,448,898,007 3-full successors outside all perfect powers with $10^{23}<n<10^{27}$.

## Direction and endpoints

For each **positive** $n$ up to and including $10^{27}$, the assertion excludes the simultaneous conditions that $p^2$ divides $n$ for every prime divisor $p$ of $n$ and that $q^3$ divides $n+1$ for every prime divisor $q$ of $n+1$. The order matters. The reversed pairs $(8,9)$ and $(12167,12168)$ are controls in Lean and in the independent checks.

The [dossier](research/erdos366-consecutive-three-full/directional-10e27/README.md) sets the main sweep's bound on $m=n+1$. For the last successor $10^{27}+1$, 7 divides it and 343 does not. Lean handles this separately. The analogous last primes at $10^{15}$ and $10^{26}$ are 7 and 101. The directional exclusion implies the two-3-full exclusion, including the stated smaller range where the **larger** member is at most $10^{26}$. The unrestricted [question](https://www.erdosproblems.com/366) is open. [PR #139](https://github.com/derekblair/math-proofs/pull/139) already reports an overlapping band and a higher one.

The canonical count uses $m=a^3 b^4 c^5$ with $a,b,c>0$, squarefree $b,c$ and coprime $b,c$. There is no restriction on common primes between $a$ and $bc$. An independent calculation in [canonical.py](preprints/erdos366/checks/canonical.py) sums exact integer cube roots with both bounding inequalities checked. For each row, removing $m=1$ gives the last column.

| Bound on $m$ | Kernels | All upper members | Positive candidates |
| --- | ---: | ---: | ---: |
| $10^7$ | 76 | 713 | 712 |
| $10^{15}$ | 8,725 | 434,572 | 434,571 |
| $10^{26}$ | 5,259,863 | 2,144,335,391 | 2,144,335,390 |
| $10^{27}$ | 9,380,000 | 4,626,664,451 | 4,626,664,450 |

### Exact Lean boundary

The common search specification is `Clear X lo hi`. It covers the cube coordinate in the half-open interval from `lo` to `hi` and the full admissible ranges of both remaining coordinates. Theorem `band_iff` proves that its Boolean evaluation has exactly this meaning. Theorem `sweep27_iff` proves the equivalence to the original assertion. In particular, the outstanding proposition is a **closed Boolean**, with no witness list, imported log, oracle or unverified classifier. Theorem `directional_of_sweep` explicitly requires its evaluation.

For the large run, `sweep27` uses $B=251189$ for the predecessor and primes through 2,500 to test squarefreeness of $b,c$. The table suffices since each is at most $2500^2$. The 44 intervals in `Closed.lean` use $B=1000$ and a table through 1,000. The theorem `exclusion15` requires no hypothesis. A direct large evaluation using the balanced sieve exceeded a 65-second diagnostic run. A separate attempt with recursion depth 20,000 was stopped at a self-imposed 10 GiB resident-memory guard on the shared machine. These are operational observations. They neither disprove the claim nor establish a lower bound for other algorithms.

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

The starting head was `3e81b66e223fa55160b1aa53d022e37cd00a7ff4`. The first commit on resumption incorporated master `1b5b27b92b65a74729239bc75202a4b1fa0a23c7`. All 72 entries in the eight checksum manifests were checked at the starting head and again on this branch. The only dossier changes are the [Pell count note](research/erdos366-consecutive-three-full/kernel-Pell/README.md) and its matching checksum. Dossier programs were treated exclusively as data. The following commands concern only the newly written verification sources in `preprints/erdos366/checks/`. They require Python 3 with the standard library, a C++20 compiler, OpenMP and the GMP 6 LP64 runtime.

```bash
python3 -I canonical.py
python3 -I coefficients.py
g++ -std=c++20 -Wall -Wextra -Werror -O3 -fopenmp census.cpp -l:libgmp.so.10 -o "$WORK/census"
export OMP_NUM_THREADS=6 OMP_STACKSIZE=8M
for mode in small reverse quartics cubes main; do
  "$WORK/census" "$mode"
done
```

## Fresh verification at the repository pin

The import closure of `MathProofs.Erdos366.Main` comprises 18 modules and 3,430 lines. The family has Git tree ID `6efe0052edd58db124a99f3f3f1c675ded1bcb45`. The repository umbrella imports that entry point. The scope of the build is the family, excluding the unrelated umbrella imports.

On 14 December 2026 the scoped build started at 04:46:51 UTC and finished at 04:53:50 UTC. It used Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The prebuilt dependency workspace matched the checked-in manifest byte for byte. The fresh project output directory began empty. All modules compiled with warnings as errors. The single-core `leanchecker` replay on CPU 12 returned 0. Its verbose module list matched the exact build closure. The 18 source hashes remained unchanged.

There are no uses of `sorry`, `admit` or `native_decide` and no added axioms in this scope. The audit traversed 835 declarations, including generated and private names, with zero nonstandard dependencies. Twenty of the 21 explicit queries returned all three standard axioms. Only `isPower_iff` omitted `Classical.choice`. The union over the audited declarations was `propext`, `Classical.choice`, `Quot.sound`. A standard axiom check does not discharge any hypotheses in the type.

### Build and replay

From `lean/`, put the pinned toolchain on the path, set `DEPS` to the directory containing a matching manifest and prebuilt `.lake/packages`, and point `WORK` at a scratch directory on the project volume. The following commands reproduce the scoped check on the verification machine.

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
sha256sum MathProofs/Erdos366/*.lean > "$out/files"
for m in Full Roots Residual Primes Balanced Fast Normal Scan Directional Closed \
         Local LocalCount LocalRows Pell PellCount Residues Powers Main; do
  guard
  f="MathProofs/Erdos366/$m"
  lean -j2 -DwarningAsError=true -R . -o "$out/$f.olean" "$f.lean"
done
guard
lean -j2 -DwarningAsError=true "$WORK/Audit.lean"
guard
LEAN_NUM_THREADS=1 taskset -c 12 leanchecker -v MathProofs.Erdos366
sha256sum -c "$out/files"
```

Use this as `$WORK/Audit.lean` for the print queries and transitive dependency audit above.

```lean
import MathProofs.Erdos366.Main

#print Erdos366.Full
#print Erdos366.Exclusion
#print Erdos366.sweep27
#check Erdos366.directional_of_sweep
#check Erdos366.exclusion15
#check Erdos366.local_iff_everywhere
#check Erdos366.Census.mem_pairs
#check Erdos366.Census.local_census
#check Erdos366.pell_test_iff
#check Erdos366.PellCheck.no_pell_solution
#check Erdos366.ramified_cube_neighbors
#print axioms Erdos366.sweep27_iff
#print axioms Erdos366.directional_of_sweep
#print axioms Erdos366.exclusion15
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

The committed PDF has seven A4 pages. Two isolated renders with plain pdfTeX produced identical bytes. Both used `SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1 pdftex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex`. The log had no overfull boxes or missing characters. All seven pages were inspected after rendering.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/erdos366/paper.tex) | `c387fbd25772dcacea9b81d4de9aba57f0001ec7455cb93beab293c45a7e5a30` |
| [paper.pdf](preprints/erdos366/paper.pdf) | `500c0d5001aee1108c0c582c58af7fd2e1d2e60ad4c4750e99fe29f71c12ece7` |
