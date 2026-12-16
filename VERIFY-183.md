# PR #183 verification — strong cliques in C₁₀-free graphs

**PARTIAL.** The upper bounds at caps 6 through 9 remain open in Lean. The current [Lean entry point](lean/MathProofs/C10StrongClique.lean) proves every lower bound, the exact profile for d ≤ 5 and d ≥ 10, and a finite obstruction equivalence at every cap.

The Lean sources and manuscript are at `15b012408a4c3b3e8258bab0011efdf59d4eaf07`. The starting revision was `2e62dbc92e65cff518683fd452ba04fdc352b215` on `brian/c10-strong-clique-sharp-large-degree`. The worktree incorporates master through `8f73672eb43ffd53f57d53417920a7250333fcf0`, including PRs #172 and #176. The master catalogue entries and library imports are retained.

## Statement and scope

The [target](lean/MathProofs/C10StrongClique/Profile.lean) takes values 0, 1, 5, 10, 18, 22, 28, 34 and 39 at d = 0 through 8, then 9d − 36 from d = 9. The quantifiers range over all finite simple hosts G with degree **at most** d. The ordinary ten-cycle exclusion allows chords. A strong clique is the edge set of a spanning subgraph H ≤ G. Any disjoint selected edges must have a bridge in G, which can lie outside H.

```lean
import MathProofs.C10StrongClique
open C10Profile

example (d : ℕ) : target d ∈ sizes d := attained d

example (d : ℕ) (r : d ≤ 5 ∨ 10 ≤ d) :
    IsGreatest (sizes d) (target d) := exact_verified d r

example : (∀ d, IsGreatest (sizes d) (target d)) ↔
    ∀ d k, remaining d k → ¬ Obstruction d k := profile_iff
```

### Newly verified cases

* `exact_five` gives 22. The [five-pair proof](lean/MathProofs/C10StrongClique/Contacts/Five/Main.lean) covers all 238 representatives. The 947 transfers use explicit pair-preserving permutations. The 373 terminal counts include checks for forced contacts and incompatible rows.
* `Contacts.seven` proves the target bound when the matching number is seven at caps 8, 9 and 10. All three proofs use the same 41 representatives. They check 45, 48 and 46 terminal counts respectively.
* `Middle.eight` proves the bound of 39 for matching number at most five at cap 8. `Middle.via_cover` and `Middle.cover_ten` rule out 55 edges with matching number at most six at cap 10. The proof uses a degree-sum bound in maximal extensions and a pentagon argument on the cover.
* `exact_ten` gives 54 and `exact_linear` proves 9d − 36 for all d ≥ 10.

### Exact remaining obligations

Each entry requires a proof of `¬ C10Profile.Obstruction d k` for every listed k. In addition to the graph hypotheses above, the selected graph must have the stated number of edges, maximum matching number exactly k and no isolated vertices. Its order is at most the edge count plus k. The bounds below are in the same order as the matching sizes.

| Cap d | Proposed maximum | Selected edges to exclude | Matching sizes k | Order bounds |
| ---: | ---: | ---: | --- | --- |
| 6 | 28 | 29 | 5 | 34 |
| 7 | 34 | 35 | 5, 6 | 40, 41 |
| 8 | 39 | 40 | 6 | 46 |
| 9 | 45 | 46 | 6 | 52 |

These are five pairs of parameters, each representing a family of graphs. [Compression](lean/MathProofs/C10StrongClique/Compression.lean) and `cases_left` show that a failure at any cap yields one of these obstructions. The reverse implication follows by using the obstruction itself. In particular the proposed linear formula still needs cap 9. No bound on host order or extra hypothesis has been inserted into the maximum problem.

A [paper argument for (6,5)](research/dossiers/c10-strong-clique/LOW-DEGREES.md#an-alternative-proof-for-five-matched-pairs-at-cap-six) avoids the large support enumeration. It remains outside the Lean proof.

The [proof map](lean/docs/c10-strong-clique.md) gives the module breakdown. The [dossier](research/dossiers/c10-strong-clique/) contains additional paper arguments, search code and historical output. Its external replays were not executed or used as proof premises. The Lean certificates prove their own coverage and bounds. All 36 files listed in the dossier’s SHA256SUMS passed checksum verification.

## Local verification

The toolchain is the [repository pin](lean/lean-toolchain) via elan. All nine package commits matched [lake-manifest.json](lean/lake-manifest.json), including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The local build held an exclusive flock on `/tmp/math-lean-build.lock` and checked for 100 GiB of available space before each compilation. The search path consisted of an initially empty output directory and the pinned dependency objects. There were no prebuilt project objects on that path.

The compilation unit was the complete import closure of `MathProofs.C10StrongClique` within the repository, plus the three standalone Lean witnesses from the dossier. The repository-wide index only adds an import. The build used direct Lean invocations in dependency order from `lean/`, with `-j4` for individual modules and `-j2` for independent certificate modules in batches of at most four. The source root for each dossier witness was its own directory. The following commands show the options and replay scope.

```bash
lean -j4 --trust=0 -DwarningAsError=true -R . -o "$out/$module.olean" "$module.lean"
for family in MathProofs.C10StrongClique MathProofs.C8StrongClique \
    C10CapFourWitness C10CapFiveWitness C10HairyNineWitness
do
    LEAN_NUM_THREADS=3 leanchecker --verbose "$family"
done
```

The replay uses Lean’s kernel against the imports of each individual fresh object. Only the eight C8 modules required by C10 are present in this build. The three standalone witnesses are audited in a separate environment because the library adapts two of them. No CI result is used.

### Fresh build and replay results

The fresh build started at 17:44:41 PST on 15 December 2026. The first batch could not write three cap-eight objects because an output directory was missing. I created the directory and resumed the build under the exclusive lock at 18:06:58 after rechecking the source checksums. The three modules compiled successfully and replay finished at 18:18:44 PST. All five replay commands exited 0. The sets of source modules, successfully built modules, fresh project and dossier objects, audited modules and replayed modules matched exactly, with 218 entries apiece after excluding the three audit probes. Source checksums remained unchanged through replay. The lowest recorded free space before a compilation was 446,187,094,016 bytes.

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, accepted the 218 source modules and all three probes with warnings treated as errors. Across these sources the counts of `sorry`, `admit` and `native_decide` were all zero. The standalone witnesses are unchanged from the preceding verification.

| Scope | Modules | Declarations | Theorems | Local axioms | Nonstandard dependencies |
| --- | ---: | ---: | ---: | ---: | ---: |
| C10 family, including umbrella | 207 | 6,773 | 3,960 | 0 | 0 |
| Imported C8 project modules | 8 | 643 | 419 | 0 | 0 |
| Standalone dossier witnesses | 3 | 122 | 87 | 0 | 0 |
| Sum of module counts | 218 | 7,538 | 4,466 | 0 | 0 |

The union of dependencies in each scope is exactly `propext`, `Classical.choice` and `Quot.sound`. Each of the 32 named C10 results below printed exactly those three axioms. The 13 standalone print commands gave subsets of the same three. The totals count module declarations across separate environments, so a witness adapted into the library and its standalone original each contribute to their respective rows.

### Axiom audit

The probe below counts emitted constants of all kinds, including private declarations and generated auxiliary declarations. A theorem is a constant with kind `thmInfo`. Local axiom declarations and nonstandard transitive dependencies are checked separately. The probe also checks that the number of imported modules in scope matches the source count.

```lean
import MathProofs.C10StrongClique
import Lean.Util.CollectAxioms
def chosen (mod : Lean.Name) : Bool := (`MathProofs.C10StrongClique).isPrefixOf mod
def expected := 207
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

#print axioms C10Profile.attained
#print axioms C10Profile.exact_small
#print axioms C10Profile.exact_three
#print axioms C10Profile.Scaffold.large_matching
#print axioms C10Profile.Seven.upper
#print axioms C10Profile.Barrier.decomposition
#print axioms C10Profile.Barrier.bound
#print axioms C10Profile.Ports.cap_four
#print axioms C10Profile.Ports.cap_five
#print axioms C10Profile.Ports.cap_six
#print axioms C10Profile.Ports.cap_seven
#print axioms C10Profile.Contacts.reach_bound
#print axioms C10Profile.Contacts.excludes
#print axioms C10Profile.Contacts.Five.upper
#print axioms C10Profile.Contacts.seven
#print axioms C10Profile.Density.closure
#print axioms C10Profile.Common.five_cover
#print axioms C10Profile.Middle.eleven
#print axioms C10Profile.Middle.eight
#print axioms C10Profile.Middle.fifty_three
#print axioms C10Profile.Middle.cover_ten
#print axioms C10Profile.exact_ten
#print axioms C10Profile.exact_linear
#print axioms C10Profile.exact_four
#print axioms C10Profile.exact_five
#print axioms C10Profile.cases_left
#print axioms C10Profile.Common.six_cover
#print axioms C10Profile.exact_tail
#print axioms C10Profile.exact_verified
#print axioms C10Profile.compress
#print axioms C10Profile.exact_iff
#print axioms C10Profile.profile_iff
```

For the shared dependencies, use the same imports, the prefix `MathProofs.C8StrongClique` and the expected count 8. For the dossier, replace the project import with imports of `C10CapFourWitness`, `C10CapFiveWitness` and `C10HairyNineWitness`, and use exact module-name membership with the expected count 3. In each additional probe, retain the counting loop and omit the family-specific print commands.

## Paper

The [eleven-page PDF](preprints/c10-strong-clique/paper.pdf) is generated from [Markdown](preprints/c10-strong-clique/paper.md). Python 3, pycairo 1.25.1, Cairo 1.18.0 and DejaVu fonts were used. Two separate outputs of [the renderer](preprints/c10-strong-clique/render.py) compared byte-for-byte equal. The checked-in PDF has SHA-256 `135b7223d701dc40400d632f74ace66aef275860741e83beea8adb7e88a08a0a`. Page 11 separates the outstanding cases from the proved results.
