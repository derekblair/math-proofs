# Verification of PR #172

**PASS.** Lean proves that every finite connected simple cubic graph on at most twenty vertices has a graceful labeling. [`CubicGraceful.through20`](lean/MathProofs/CubicGraceful/Main.lean) uses all four verified censuses and has no census hypotheses. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Statement

[Main.lean](lean/MathProofs/CubicGraceful/Main.lean) applies `through20_of_censuses` to the four closed census theorems. As in the [paper](preprints/cubic-graceful/paper.pdf), the graph may have any finite vertex type. The theorem requires connectivity, degree three at each vertex and the order bound. It requires no chosen ordering or labeling. The [proof map](lean/docs/cubic-graceful.md) describes the reduction.

An independent import of [the umbrella](lean/MathProofs/CubicGraceful.lean) checked the following expanded statement. It uses the actual neighbor sets, the cardinality of the unordered edge set and the absolute difference on each edge.

```lean
import MathProofs.CubicGraceful

example {V : Type*} [Finite V] (G : SimpleGraph V)
    (conn : G.Connected) (hc : ∀ v, Nat.card (G.neighborSet v) = 3)
    (hn : Nat.card V ≤ 20) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ x, f x ≤ Nat.card G.edgeSet) ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ Nat.card G.edgeSet →
        ∃! e : G.edgeSet, Sym2.lift
          ⟨fun x y => max (f x) (f y) - min (f x) (f y),
            fun x y => by dsimp only; rw [max_comm, min_comm]⟩ e.val = d :=
  CubicGraceful.through20 conn hc hn
```

## Census proofs

[Direct enumeration](lean/MathProofs/CubicGraceful/Twelve.lean) handles orders through twelve. For each larger even order, each connected representative has a checked isomorphism to a decoded graph. The kernel also checks disconnected representatives. Within each list it checks strictly increasing graph invariants across all batch boundaries. Each row weight bounds its orbit size from below. The two weight sums reach the [upper bound on all labeled graphs](lean/MathProofs/CubicGraceful/DegreeBound.lean), forcing equality and completeness by [`Refine.close`](lean/MathProofs/CubicGraceful/Certificate.lean).

| Order | Connected rows | Disconnected rows | Leaf checks | Connected weight | Disconnected weight |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 14 | 509 | 31 | 34 | 19,491,385,914,000 | 15,245,900,670 |
| 16 | 4,060 | 147 | 272 | 50,233,275,604,512,000 | 29,683,109,280,825 |
| 18 | 41,301 | 809 | 4,160 | 187,663,723,374,359,232,000 | 84,114,515,340,655,800 |
| 20 | 510,489 | 5,855 | 33,280 | 975,937,986,889,287,117,696,000 | 335,974,271,076,054,435,825 |

Each leaf checks a list of up to 16 entries by `decide +kernel`. At order 20 [the term elaborator](lean/MathProofs/CubicGraceful/Input.lean) expands the compact connected rows before these checks. The proof imports no external graph catalogue.

## Fresh build and audit

The verified Lean sources are at `57683f7143b99de16e701636cb1a0f0798ddbe12`, including master through `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`. The master merges left the scoped modules, pins and paper unchanged.

The first build of `Main.lean` exposed a substitution error in `through14`, `through16` and `through18`. The new `through_next` lemma uses the degree sum to pass from an even bound to the next one. It generalizes the vertex count without retaining a competing substitution. I built the corrected `Main` and its only dependent in this family, the umbrella, against the 168 fresh, unchanged prerequisites. The public theorem statements are unchanged.

The toolchain was Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). All nine package revisions matched [the manifest](lean/lake-manifest.json), including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The family and the nine original dossier modules used separate empty output directories. Each search path contained only the corresponding fresh output and the pinned dependency objects in addition to the toolchain. Builds held `/tmp/math-lean-build.lock` and checked for at least 100 GiB free before compilation. Independent batches within a build used at most 16 workers.

From `lean/` the independent batches used

```sh
lean -j1 -DElab.async=false --trust=0 -DwarningAsError=true -R . -o "$out/${src%.lean}.olean" "$src"
```

The other family modules used the same command or `-j10` with default elaborator scheduling. The dossier modules used `-j3` and their respective source directories as roots. All final builds and probes exited 0. The set of tracked family sources matched both the fresh objects and the modules reached by the umbrella import. I checked the dossiers separately against their nine source paths.

I also replayed 16 modules with `LEAN_NUM_THREADS=1 leanchecker --verbose`, including `Main`, `Input` and the general proof infrastructure. This supplemental replay checked those modules against their imports. The large finite checks ran in the fresh kernel build above.

```sh
LEAN_NUM_THREADS=1 leanchecker --verbose MathProofs.CubicGraceful.{Imports,Graph,Mass,Evaluate,DegreeBound,Refine,Decode,Normalize,Enumerate,Check,Readback,Census,Certificate,Partition,Input,Main}
```

The family probe printed 20 named axiom lists with `#print axioms`. Both probes ran `Lean.collectAxioms` on every declaration by module of origin, including private and generated names. The headline probe selected the module prefix `MathProofs.CubicGraceful`. The dossier probe selected the nine source modules individually. The two scopes are disjoint.

| Scope | Modules | Declarations | Theorems | Local axioms | Nonstandard dependencies |
| --- | ---: | ---: | ---: | ---: | ---: |
| Headline family | 170 | 113,809 | 113,596 | 0 | 0 |
| Research dossiers | 9 | 135 | 91 | 0 | 0 |
| **Total** | **179** | **113,944** | **113,687** | **0** | **0** |

```text
'CubicGraceful.through20' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.census14' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.census16' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.census18' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubicGraceful.census20' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The case-insensitive source scan found zero occurrences of the tokens `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `opaque`, `implemented_by`, `ofReduceBool` or `ofReduceNat`, and no `decide +native`. I checked every file against its Git blob. From the repository root the following command gives SHA-256 `436234d7807a93770589b83fd629551e6cb5466cd83c089c80e7d2202bd6848d` for the 179-file checksum list.

```sh
git ls-files -z 'lean/MathProofs/CubicGraceful*.lean' 'research/cubic-graceful-census/*.lean' |
  xargs -0 sha256sum | sha256sum
```

<details>
<summary>Reproduce the declaration audit after building the family</summary>

Run this probe with `lean -j1 --trust=0 -DwarningAsError=true` using the same search path as the build. The module filter includes the umbrella and all descendants.

```lean
import MathProofs.CubicGraceful
import Lean.Util.CollectAxioms

#print axioms CubicGraceful.through20

def chosen (mod : Lean.Name) : Bool := (`MathProofs.CubicGraceful).isPrefixOf mod
def expected := 170

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut modules := 0
  let mut decls := 0
  let mut theorems := 0
  let mut extra := 0
  let mut localAxioms := 0
  let mut allAxioms : NameSet := {}
  let approved := [``propext, ``Classical.choice, ``Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if chosen mod then
      modules := modules + 1
      IO.println s!"MODULE {mod} {data.constNames.size}"
      for name in data.constNames do
        decls := decls + 1
        match env.find? name with
        | some (.thmInfo _) => theorems := theorems + 1
        | some (.axiomInfo _) => localAxioms := localAxioms + 1
        | some _ => pure ()
        | none => throwError "missing declaration {name}"
        let axioms ← collectAxioms name
        for ax in axioms do
          allAxioms := allAxioms.insert ax
          unless approved.contains ax do
            extra := extra + 1
            IO.println s!"NONSTANDARD {name} {ax}"
  IO.println s!"modules={modules} declarations={decls} theorems={theorems} local_axioms={localAxioms} nonstandard={extra} axioms={allAxioms.toList}"
  unless modules == expected && decls > 0 && localAxioms == 0 && extra == 0 do
    throwError "module or axiom audit failed"
```

</details>

## Data and paper

I independently extracted each connected code from the Lean source, taking the residue modulo 30 factorial for the packed order-20 entries. At each of the four orders the sorted codes agreed exactly with [the supplied stream](preprints/cubic-graceful/census/codes.txt.xz), with no duplicates. The full decompressed stream contains 556,471 rows and has SHA-256 `36c95e0d2c09e52fc58b9227104d1714ad4bc08ee592345ec4477dbd2672352a`. All four dossier manifests passed `sha256sum -c`.

The [seven-page PDF](preprints/cubic-graceful/paper.pdf) and its [source](preprints/cubic-graceful/paper.tex) are unchanged from the two byte-identical offline builds recorded at [`9b1d3e722`](https://github.com/derekblair/math-proofs/blob/9b1d3e7220b0b87279008e11b16b52684b02f397/VERIFY-172.md). I checked the page count, theorem text and both hashes again.

| Artifact | SHA-256 |
| --- | --- |
| `paper.tex` | `d344df5e615e9141faebc1febd0622dbc705e400f46999df490fb5fb0cce742a` |
| `paper.pdf` | `2682e0864a75baad3e50b63e9331bbdc2be2d876ea9a994453f6ee05a85eccb2` |

## Earlier independent computation

The [original verification record](https://github.com/derekblair/math-proofs/blob/a88e60d3da01e8b658b8f6e0706d4526e2366a8a/VERIFY-172.md) documents the earlier independent computational check, the 128 dossier controls and negative tests. The [replay instructions](preprints/cubic-graceful/census/README.md) give per-order totals and checksums. These checks are separate from the Lean proof. The additional prescribed-bridge, diamond and minimal-defect investigations are outside the headline.
