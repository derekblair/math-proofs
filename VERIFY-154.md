# Verification of PR #154 · Sharp dyadic cycle bounds in regular A₅ lifts

**PASS.** For all regular $A_5$ voltage lifts of $K_{3,3}$ the sharp upper bound on the least dyadic cycle length is 16. For the cube it is 32. In tree gauge exactly 960 cube assignments attain 32. They form sixteen free simultaneous $A_5$ conjugation orbits and give connected covers. All these statements are unconditional in Lean.

[PR #154](https://github.com/derekblair/math-proofs/pull/154) · [Manuscript](preprints/a5-lifts/paper.pdf) · [TeX](preprints/a5-lifts/paper.tex) · [Lean](lean/MathProofs/A5Lifts.lean) · [Proof map](lean/docs/a5-lifts.md)

## Statement and proof review

I compared the [original claim and table](research/erdos-gyarfas/a5-lifts/README.md) with the [public Lean statements](lean/MathProofs/A5Lifts/Main.lean).

* **Group and graph.** The group is Mathlib's `alternatingGroup (Fin 5)`, acting on the 60 sheets by right multiplication. In `k33_bound` and `cube_bound` the only hypothesis on the voltage function is inversion on reverse edges. No generation, transitivity or connectedness premise is present. The gauge reductions apply to these arbitrary functions.
* **Cycle.** A witness is a Mathlib graph walk from a vertex to itself satisfying `IsCycle`, with length explicitly in the list. Its projection to the base may repeat vertices. The bounds are attained by connected examples, via `k33_attained` and `cube_attained`.
* **Counting.** The count is over `Fin 5 → alternatingGroup (Fin 5)` with tree labels fixed to the identity. `cube_sharp` proves the exact set cardinality and connectedness of every member. `cube_orbits` and `parameter_injective` identify the set bijectively with a row and a conjugator. Base symmetries are used to transfer properties between rows. They do not enter the count.
* **Coverage.** I constructed a proof by induction over prefixes. Each entry exhibits a short cycle on available edges or a conjugator that fixes the prefix and sends the next label to a checked child. The 169 rows contain 9,759 short-cycle witnesses and 381 conjugation steps, giving $169\cdot 60$ entries. The only remaining leaves are the sixteen cube tuples. No search completeness assertion is imported. `decide +kernel` reduces the finite checks in the kernel.
* **Minimality.** The small-cycle exclusion is a proved half-path test, specialized from the existing linear $C_3$ work. Heights certify connectedness. The two cube examples at indices 0 and 8 and fourteen explicit isomorphisms handle the full list. An additional check, `literalWalks_ok`, validates the 32-cycle data for every row.

## Independent checks outside Lean

I reconstructed the group and lift operations, checked the certificate rows, and materialized the three direct examples and the fourteen other cube graphs. A traversal from one vertex reached all 360 vertices of the bipartite example and all 480 vertices in each cube lift. I checked the original [sixteen projected walks](research/erdos-gyarfas/a5-lifts/a5-witnesses.txt) against the packed lifted walks and independently formed 960 distinct conjugates. All sixteen rows in the paper agree with the Lean list.

For a separate negative check, I enumerated simple paths from **every** base vertex on the identity sheet, allowing visits below the starting base index. At half-lengths 2 and 4 there were 36 and 144 paths on the $K_{3,3}$ example. On each cube example the totals at 2, 4 and 8 were 48, 192 and 2,688. Grouping by start and full endpoint gave no pair with disjoint interiors. Together with the literal cycles these checks give the stated minima.

I wrote a separate enumeration for the first three dyadic lengths. It gives the following totals. The first three numeric columns are outside the Lean headline. The final column also follows from the Lean proof.

| Base | 4 | 8 | 16 | No 4, 8 or 16 | Sum |
| --- | ---: | ---: | ---: | ---: | ---: |
| $K_{3,3}$ | 1,838,500 | 10,750,220 | 371,280 | 0 | 12,960,000 |
| $Q_3$ | 74,591,105 | 620,120,215 | 82,887,720 | 960 | 777,600,000 |

To reproduce the computation with the [numbering and chord orders](lean/docs/a5-lifts.md), generate all cyclically nonbacktracking closed base walks of the three lengths. Retain the smallest vertex word under rotation and reversal, once each. There are 9, 45 and 4,185 words on $K_{3,3}$ and 6, 24 and 4,194 on $Q_3$. For each word record the largest one-based chord index used. Immediate reversal cannot occur because a lifted edge followed by its reverse returns to the identical lifted vertex.

```text
visit(prefix, H, best)
    for length in 4, 8, 16 below best, in order
        for words of that length with largest chord index equal to prefix length
            start at the identity and multiply labels along the word
            if final sheet is identity and all pre-return (base, sheet) pairs differ
                lower best to this length and end both loops
    weight = 120 / |H|
    if prefix is full or best is 4
        add weight * 60^(number of unused chords) to bin best
        return
    for a in 0..59
        if a is the least index in its H-conjugacy orbit
            visit(prefix followed by a, centralizer of a in H, best)

visit(empty, S5, infinity)
```

Conjugation by any element of $S_5$ permutes the even permutations and preserves the tests. The prefix stabilizer therefore gives one child per orbit of extensions, and the orbit size gives the weight. The earlier best persists under every extension. Only newly available walks can improve it. The infinity bin here is the remainder through 16. The cube remainder consists of eight $S_5$ orbits of size 120. I expanded them and compared the resulting set element by element with the union of the sixteen $A_5$ orbits proved in Lean. The two sets agree. Section 6 also derives the 4-cycle counts directly from the square products.

### Direct count without a symmetry quotient

I also checked the same histogram by a shorter calculation that uses the Lean result for the last column. For $L=4,8$ count assignments avoiding any cyclically nonbacktracking closed lift of length $L$. For $L=4$ this excludes exactly the 4-cycles. For $L=8$ it excludes both 4- and 8-cycles. Indeed a square traversed twice qualifies. Conversely if an 8-step closed lift repeats a vertex before the return, a shortest segment between equal vertices has length at most four. Bipartiteness and the absence of immediate reversals force this segment to be a simple square.

For each word delete tree factors and rotate to bring its highest-index chord $x$ first. Reverse the orientation if needed. In these finite lists that chord occurs once or twice, always in the same direction after orientation, as checked below. For $xU$ forbid $x=U^{-1}$. For $xUxV$ store a bit for each $x$ satisfying $V=(xUx)^{-1}$. A prefix only needs the tests whose final variable has just become available. All 60 choices of that variable fit in one bit set. The last level counts the remaining bits directly.

<details>
<summary>Standalone numerical check in Python 3.10+ using the standard library</summary>

```python
from itertools import permutations

def even(p):
    return sum(a > b for i,a in enumerate(p) for b in p[i+1:]) % 2 == 0

A = [p for p in permutations(range(5)) if even(p)]
M = [[A.index(tuple(p[i] for i in q)) for q in A] for p in A]
I = [row.index(0) for row in M]
twice = [[0]*60 for _ in A]
for u in range(60):
    for x in range(60):
        v = I[M[M[x][u]][x]]
        twice[u][v] |= 1 << x

def avoid(n, length):
    chords = ([(1,4),(1,5),(2,4),(2,5)] if n == 6 else
              [(2,3),(4,5),(4,6),(5,7),(6,7)])
    idx = {e:i for i,e in enumerate(chords,1)}
    idx.update({(b,a):-i for (a,b),i in list(idx.items())})
    def adj(u,v):
        return u//3 != v//3 if n == 6 else (u^v) in (1,2,4)
    r = len(chords)
    tests = [set() for _ in range(r+1)]
    def extend(p):
        if len(p) < length:
            for v in range(n):
                if adj(p[-1],v) and (len(p)<2 or p[-2]!=v):
                    extend(p+(v,))
            return
        if not adj(p[-1],p[0]) or p[1]==p[-1] or p[-2]==p[0]:
            return
        w = tuple(idx[e] for e in zip(p,p[1:]+p[:1]) if e in idx)
        k = max(map(abs,w))
        if -k in w:
            w = tuple(-i for i in reversed(w))
        assert -k not in w and w.count(k) in (1,2)
        j = w.index(k)
        t = w[j+1:]+w[:j]
        if k in t:
            j = t.index(k)
            tests[k].add((t[:j],t[j+1:]))
        else:
            tests[k].add((t,None))
    for v in range(n):
        extend((v,))

    labels = [0]*(2*r+1)
    def prod(w):
        g = 0
        for i in w:
            g = M[g][labels[i]]
        return g
    def count(k):
        allowed = (1<<60)-1
        for u,v in tests[k]:
            mask = 1 << I[prod(u)] if v is None else twice[prod(u)][prod(v)]
            allowed &= ~mask
        if k == r:
            return allowed.bit_count()
        total = 0
        while allowed:
            x = allowed.bit_length()-1
            allowed ^= 1 << x
            labels[k], labels[-k] = x, I[x]
            total += count(k+1)
        return total
    return count(1)

for n in (6,8):
    print(n, avoid(n,4), avoid(n,8), flush=True)
```

</details>

```text
6 11121500 371280
8 703008895 82888680
```

The output columns are base order, count avoiding 4, and count avoiding both 4 and 8. Subtract consecutive counts starting from $60^4$ or $60^5$ to obtain the first two bins. Subtract the formally proved remainder from the last output column to obtain the bin for 16. This check has no orbit weights, dossier inputs or Lean proof dependencies in its computation.

## Provenance and isolation

The PR started at `f2ba4c82af30243a9cc06d3ac5131c5b68317ea2`. Union `d1a83df60f41498a1aeccf3f9ba02ff92a8164a7` brought in master `99a35a27571248e3ccaf5b97cd7a66b1d5fb9e48`. The [six-file dossier](research/erdos-gyarfas/a5-lifts/) retains tree `f935e4aed252cc6431f25770e866db5ceb32343c`. I treated the dossier as data only. I neither ran nor compiled its programs. The new umbrella is imported by [Mathproofs.lean](lean/Mathproofs.lean).

The checked proof commit is `349baeba083640684dae47d7e65f70cd16f2aa42`. The manuscript, index and receipt follow it. The toolchain, Lake configuration, manifest and upstream Lean modules are unchanged. All nine dependency checkouts matched their pinned commits.

```bash
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
src=349baeba083640684dae47d7e65f70cd16f2aa42
git diff --exit-code "$src" HEAD -- lean/MathProofs/A5Lifts{,.lean} lean/Mathproofs.lean
git diff --exit-code f2ba4c82a HEAD -- research/erdos-gyarfas/a5-lifts
git diff --exit-code 99a35a275 HEAD -- lean/MathProofs/ErdosGyarfas/LinearC3 \
  lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
```

## Clean build

The build used an archive of the checked commit and an empty output directory. The only warm inputs were the installed toolchain and pinned external dependencies. The existing project outputs were absent from `LEAN_PATH`. The shared lock serialized builds, with free space on the root filesystem checked after acquiring it.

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

Run in Bash from the repository root with `TC` pointing to the pinned toolchain, `PKGS` to the materialized dependencies and `WORK` to a scratch directory on the project volume. The commands below include the machine's disk guard. The family scan found no matches across 17 files and 5,793 lines. The three upstream files also pass a word-based scan for proof gaps and native decisions. All twenty compiler invocations (three upstream modules and seventeen family modules) exited 0 with warnings treated as errors.

```bash
set -euo pipefail
export PATH="$TC/bin:$PATH" LEAN_SYSROOT="$TC"
exec 9>/tmp/dominic-lean-build.lock
flock 9
df -h / .
test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
cert=$(mktemp -d "$WORK/fresh.XXXXXX")
mkdir "$cert/src" "$cert/out"
git archive "$src" lean/MathProofs/A5Lifts{,.lean} lean/MathProofs/ErdosGyarfas/LinearC3 \
  lean/lean-toolchain lean/lake-manifest.json lean/lakefile.lean | tar -xf - -C "$cert/src"
export LEAN_PATH="$cert/out:$TC/lib/lean"
for pkg in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible Cli; do
  LEAN_PATH="$LEAN_PATH:$PKGS/$pkg/.lake/build/lib/lean"
done
cd "$cert/src/lean"
lean --version
export PKGS
python3 - <<'PY'
import json,os,subprocess
from pathlib import Path
for p in json.load(open('lake-manifest.json'))['packages']:
    pkg=Path(os.environ['PKGS'])/p['name']
    rev=subprocess.check_output(['git','-C',pkg,'rev-parse','HEAD'],text=True).strip()
    assert rev==p['rev']
    print(p['name'],rev)
PY
scope=(MathProofs/A5Lifts.lean MathProofs/A5Lifts/*.lean)
if grep -nE 'sorry|admit|native_decide|set_option|^axiom|^opaque|implemented_by|@\[extern|^unsafe' "${scope[@]}"; then
  exit 3
else
  test "$?" = 1
fi
if grep -nwE 'sorry|admit|native_decide' MathProofs/ErdosGyarfas/LinearC3/{Base,Collision,VoltageLift}.lean; then
  exit 3
else
  test "$?" = 1
fi
cat >"$cert/modules" <<'MODULES'
MathProofs.ErdosGyarfas.LinearC3.Base
MathProofs.ErdosGyarfas.LinearC3.Collision
MathProofs.ErdosGyarfas.LinearC3.VoltageLift
MathProofs.A5Lifts.Tables
MathProofs.A5Lifts.Group
MathProofs.A5Lifts.Walk
MathProofs.A5Lifts.Cover
MathProofs.A5Lifts.Exceptions
MathProofs.A5Lifts.Orbit
MathProofs.A5Lifts.Minimal
MathProofs.A5Lifts.Connected
MathProofs.A5Lifts.Symmetry
MathProofs.A5Lifts.Examples
MathProofs.A5Lifts.K33
MathProofs.A5Lifts.Cube1
MathProofs.A5Lifts.Cube16
MathProofs.A5Lifts.Cube17
MathProofs.A5Lifts.Cube
MathProofs.A5Lifts.Main
MathProofs.A5Lifts
MODULES
while read -r m; do
  f=${m//.//}
  mkdir -p "$cert/out/$(dirname "$f")"
  nice -n 10 lean -DwarningAsError=true -R . -o "$cert/out/$f.olean" \
    -i "$cert/out/$f.ilean" "$f.lean"
done <"$cert/modules"
cd "$cert"
```

## Kernel replay and axiom audit

Six type checks instantiate the two universal bounds, both sharp examples, the exact count with connectedness, and the free-orbit characterization. The audit prints the dependencies of 63 named declarations, then calls `Lean.collectAxioms` on every declaration from the family, including private names and generated declarations. It fails on an empty result or an unexpected axiom.

<details>
<summary>Audit.lean</summary>

```lean
import MathProofs.A5Lifts
import Lean
open A5Lifts EGLinearC3 SimpleGraph

example (α : Fin 6 → Fin 6 → alternatingGroup (Fin 5))
    (hα : ∀ u v, K33.Adj u v → α v u = (α u v)⁻¹) :
    ∃ u, ∃ p : (voltageLift K33 α hα).Walk u u, p.IsCycle ∧
      (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) := A5Lifts.k33_bound α hα

example (α : Fin 8 → Fin 8 → alternatingGroup (Fin 5))
    (hα : ∀ u v, Q3.Adj u v → α v u = (α u v)⁻¹) :
    ∃ u, ∃ p : (voltageLift Q3 α hα).Walk u u, p.IsCycle ∧
      (p.length = 4 ∨ p.length = 8 ∨ p.length = 16 ∨ p.length = 32) := A5Lifts.cube_bound α hα

example :
    ∃ c : Fin 4 → alternatingGroup (Fin 5),
    let G := lift .k33 c
    G.Connected ∧ ¬ Cycle G 4 ∧ ¬ Cycle G 8 ∧ Cycle G 16 := A5Lifts.k33_attained

example : ∃ c : Labels .q3, (lift .q3 c).Connected ∧ First32 (lift .q3 c) := A5Lifts.cube_attained

example :
    {c : Fin 5 → alternatingGroup (Fin 5) | First32 (lift .q3 c)}.ncard = 960 ∧
    (∀ c : Fin 5 → alternatingGroup (Fin 5), First32 (lift .q3 c) → (lift .q3 c).Connected) := A5Lifts.cube_sharp

example :
    (∀ c : Labels .q3, ¬ Short .q3 c ↔ ∃ i : Fin 16, ∃ g : A, c = twist g (representative i)) ∧
    (∀ (i j : Fin 16) (g : A), twist g (representative i) = representative j → i = j ∧ g = 1) := A5Lifts.cube_orbits

#print axioms A5Lifts.every_iff
#print axioms A5Lifts.elem_zero
#print axioms A5Lifts.elem_inj
#print axioms A5Lifts.card_A
#print axioms A5Lifts.elem_surjective
#print axioms A5Lifts.mul_lt
#print axioms A5Lifts.elem_mul
#print axioms A5Lifts.rev_lt
#print axioms A5Lifts.elem_rev
#print axioms A5Lifts.step_sound
#print axioms A5Lifts.unpack_inj
#print axioms A5Lifts.edge_sound
#print axioms A5Lifts.checkWalk_sound
#print axioms A5Lifts.twist_one
#print axioms A5Lifts.twist_mul
#print axioms A5Lifts.twist_edge
#print axioms A5Lifts.twist_cycle
#print axioms A5Lifts.twist_short
#print axioms A5Lifts.covered_end
#print axioms A5Lifts.agrees_snoc
#print axioms A5Lifts.elem_conj
#print axioms A5Lifts.agrees_twist
#print axioms A5Lifts.covered_step
#print axioms A5Lifts.exceptional_length
#print axioms A5Lifts.rep_mem
#print axioms A5Lifts.rep_exists
#print axioms A5Lifts.unique_conjugator
#print axioms A5Lifts.parameter_injective
#print axioms A5Lifts.parameter_count
#print axioms A5Lifts.step_lt
#print axioms A5Lifts.noShortCycleMITM_sound
#print axioms A5Lifts.spanning_sound
#print axioms A5Lifts.checkMap_sound
#print axioms A5Lifts.Extreme.transport
#print axioms A5Lifts.k33_sharp
#print axioms A5Lifts.extreme1
#print axioms A5Lifts.extreme2
#print axioms A5Lifts.exceptional_extreme
#print axioms A5Lifts.literalWalks_ok
#print axioms A5Lifts.coverK_1
#print axioms A5Lifts.coverK_16
#print axioms A5Lifts.coverK_17
#print axioms A5Lifts.coverK
#print axioms A5Lifts.coverQ_1
#print axioms A5Lifts.coverQ_16
#print axioms A5Lifts.coverQ_17
#print axioms A5Lifts.coverQ
#print axioms A5Lifts.k33_gauged
#print axioms A5Lifts.exceptional_iff
#print axioms A5Lifts.cube_extreme
#print axioms A5Lifts.cube_count
#print axioms A5Lifts.cube_orbits
#print axioms A5Lifts.k33_bound
#print axioms A5Lifts.cube_bound
#print axioms A5Lifts.cycle_iff
#print axioms A5Lifts.k33_attained
#print axioms A5Lifts.first32_iff
#print axioms A5Lifts.cube_sharp
#print axioms A5Lifts.cube_attained
#print axioms EGLinearC3.gauge_reduction_K33
#print axioms EGLinearC3.gauge_reduction_Q3
#print axioms EGLinearC3.HasSimpleCycle.exists_isCycle
#print axioms EGLinearC3.hasSimpleCycle_of_isCycle
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let root := `MathProofs.A5Lifts
  let mut names : Array String := #[]
  let mut used : Array Name := #[]
  let mut unexpected := 0
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx]!
    unless root.isPrefixOf mod do continue
    names := names.push n.toString
    for ax in (← Lean.collectAxioms n) do
      unless used.contains ax do used := used.push ax
      unless allowed.contains ax do
        unexpected := unexpected + 1
        IO.println s!"Unexpected dependency {mod} {n} {ax}"
  IO.FS.writeFile "constants.txt" (String.intercalate "\n" (names.qsort (· < ·)).toList ++ "\n")
  IO.println s!"COLLECT_AXIOMS_SUMMARY checked={names.size} non_standard={unexpected} distinct_axioms={used.toList}"
  if names.isEmpty || unexpected != 0 then throwError "Axiom check failed"
```

</details>

Save the block as `$cert/Audit.lean`. The two checker runs used CPU 0 with one thread. I confirmed that the replay process had affinity list `0`. The deliberately missing module failed with exit code 1. Replay of the umbrella succeeded with exit code 0, and its verbose log names all seventeen family modules.

```bash
nice -n 10 lean -DwarningAsError=true Audit.lean > axioms.txt
if LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker \
    MathProofs.A5Lifts.NoSuchModule154 >negative.txt 2>&1; then
  exit 5
else
  test "$?" = 1
fi
LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker --verbose \
  MathProofs.A5Lifts 2>&1 | tee replay.txt
test "$(grep -c '^replaying MathProofs.A5Lifts' replay.txt)" = 17
flock -u 9
```

```text
replaying MathProofs.A5Lifts.Tables
replaying MathProofs.A5Lifts.Cube1
replaying MathProofs.A5Lifts.Exceptions
replaying MathProofs.A5Lifts.Main
replaying MathProofs.A5Lifts.Cover
replaying MathProofs.A5Lifts.Group
replaying MathProofs.A5Lifts.Minimal
replaying MathProofs.A5Lifts.Orbit
replaying MathProofs.A5Lifts.Cube16
replaying MathProofs.A5Lifts.Connected
replaying MathProofs.A5Lifts.K33
replaying MathProofs.A5Lifts.Examples
replaying MathProofs.A5Lifts.Cube
replaying MathProofs.A5Lifts.Cube17
replaying MathProofs.A5Lifts.Symmetry
replaying MathProofs.A5Lifts.Walk
replaying MathProofs.A5Lifts
COLLECT_AXIOMS_SUMMARY checked=846 non_standard=0 distinct_axioms=[propext, Classical.choice, Quot.sound]
```

The audit examined 846 declarations by origin module. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.

<details>
<summary>Named declarations and axiom output</summary>

```text
'A5Lifts.every_iff' depends on axioms: [propext, Quot.sound]
'A5Lifts.elem_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.elem_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.card_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.elem_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.mul_lt' depends on axioms: [propext, Quot.sound]
'A5Lifts.elem_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.rev_lt' depends on axioms: [propext, Quot.sound]
'A5Lifts.elem_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.step_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.unpack_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.edge_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.checkWalk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.twist_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.twist_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.twist_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.twist_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.twist_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.covered_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.agrees_snoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.elem_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.agrees_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.covered_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.exceptional_length' does not depend on any axioms
'A5Lifts.rep_mem' depends on axioms: [propext]
'A5Lifts.rep_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.unique_conjugator' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.parameter_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.parameter_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.step_lt' depends on axioms: [propext, Quot.sound]
'A5Lifts.noShortCycleMITM_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.spanning_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.checkMap_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.Extreme.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.k33_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.extreme1' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.extreme2' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.exceptional_extreme' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.literalWalks_ok' depends on axioms: [propext, Quot.sound]
'A5Lifts.coverK_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.coverK_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.coverK_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.coverK' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.coverQ_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.coverQ_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.coverQ_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.coverQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.k33_gauged' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.exceptional_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.cube_extreme' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.cube_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.cube_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.k33_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.cube_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.cycle_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.k33_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.first32_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.cube_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'A5Lifts.cube_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.gauge_reduction_K33' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.gauge_reduction_Q3' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.HasSimpleCycle.exists_isCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.hasSimpleCycle_of_isCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## Manuscript

The [reproduction instructions](preprints/a5-lifts/README.md) specify the environment and flags. Two isolated directories containing only the same TeX source, each typeset twice, produced byte-identical 6-page PDFs. The final logs have no warnings or box diagnostics. The committed PDF matches both builds.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/a5-lifts/paper.tex) | `f7ab6ce0200520850c099c3ddfcb6b9ecd336fad1676a778fe18d055634781db` |
| [paper.pdf](preprints/a5-lifts/paper.pdf) | `c7f5bf2327f58d6e800391f03b861a68279669ca0da982e634f088209335ecd2` |
