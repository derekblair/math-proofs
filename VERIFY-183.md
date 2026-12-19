# PR #183 verification — strong cliques in C₁₀-free graphs

**PASS.** The [Lean entry point](lean/MathProofs/C10StrongClique.lean) proves the exact maximum at every natural degree cap. All five outstanding cases are closed. No upper bound depends on a separate computational result.

The proof sources and paper are at `2b044cb697fdcbb6239a47be5c968e88038c97a7`. Work started from `1ad830a59b8ee9e2833407d15e226428603793a0` on `brian/c10-strong-clique-sharp-large-degree`. The branch incorporates master through `37c336bacdf9a49de79c21a2f18ede96568e8c06` with both catalogue entries and both library imports retained.

## Statement and scope

The [target](lean/MathProofs/C10StrongClique/Profile.lean) is 0, 1, 5, 10, 18, 22, 28, 34 and 39 for d = 0 through 8 respectively, then 9d − 36 from d = 9. The maximum ranges over all finite simple graphs G of degree **at most** d. The forbidden cycle is an ordinary ten-cycle, with chords allowed. The selected graph H is a spanning subgraph of G. Disjoint selected edges must have endpoints joined in G. That joining edge need not be selected.

```lean
import MathProofs.C10StrongClique
open C10Profile

example (d : ℕ) : IsGreatest (sizes d) (target d) := exact_verified d

example (d : ℕ) (h : 9 ≤ d) : IsGreatest (sizes d) (9*d-36) := exact_linear d h

example (d k : ℕ) : ¬ Obstruction d k := no_obstruction d k
```

The former range argument to `exact_verified` is gone. The hypothesis of `exact_linear` is now 9 ≤ d. [Compression](lean/MathProofs/C10StrongClique/Compression.lean) and `middle` use a smaller host and a maximum matching within the proof. The final maximum has no restriction on host order or matching number. The lower bound is still `attained d`.

### Cases discharged

| Cap | Exact maximum | Selected edges excluded | Matching number | Main proof |
| ---: | ---: | ---: | ---: | --- |
| 6 | 28 | 29 | 5 | `Six.five_pairs` |
| 7 | 34 | 35 | 5 | `Six.five_pairs` |
| 7 | 34 | 35 | 6 | `Sparse.upper` and `Sparse.all` |
| 8 | 39 | 40 | 6 | `Sparse.upper` and `Sparse.all` |
| 9 | 45 | 46 | 6 | `Sparse.upper` and `Sparse.all` |

* The [five-pair proof](lean/MathProofs/C10StrongClique/Six/Main.lean) formalizes the [cap-six argument](research/dossiers/c10-strong-clique/LOW-DEGREES.md#an-alternative-proof-for-five-matched-pairs-at-cap-six) and extends it to cap seven. Degree sums restrict the pieces of a matching decomposition. Forced bridges, short paths and Hall’s theorem exclude the resulting cover.
* For six matched pairs, [choose a maximum matching](lean/MathProofs/C10StrongClique/Sparse/Minimum.lean) whose endpoints span as few ambient edges as possible. If xy is matched and xz is selected with z outside the matching, then z has at least as many neighbors among the other eleven endpoints as y does. Otherwise exchanging xy for xz would decrease the minimum. The [row estimates](lean/MathProofs/C10StrongClique/Sparse/Rows.lean) use this fact to rule out exterior neighbors. The [count](lean/MathProofs/C10StrongClique/Sparse/Budget.lean) combines the two rows of each pair and accounts for optional edges.
* [One order](lean/MathProofs/C10StrongClique/Sparse/Order.lean) covers 235 representatives at all three caps. The data contain 582 transfers, 5,994 nine-edge paths excluding optional edges, 781 exchange tests and four applications of the two-root test. There are 262 terminal counts at cap seven and 257 each at caps eight and nine. For the last representative, each of the 45 possible extra edges gives a transfer to an earlier case. When the support induces a [six-clique with matched leaves](lean/MathProofs/C10StrongClique/Sparse/Carriers.lean), at most six selected edges in the entire host miss the centers.

The [proof map](lean/docs/c10-strong-clique.md) gives the module breakdown. The [dossier](research/dossiers/c10-strong-clique/) contains additional paper arguments, search code and historical output. Its external replays were not executed or used as proof premises. The Lean certificates prove their own coverage and bounds. All 36 files listed in the dossier’s SHA256SUMS passed checksum verification.

## Local verification

The toolchain is the [repository pin](lean/lean-toolchain) via elan. All nine package commits matched [lake-manifest.json](lean/lake-manifest.json), including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The local build held an exclusive flock on `/tmp/math-lean-build.lock` and checked for 100 GiB of available space before each compilation. The search path consisted of an initially empty output directory and the pinned dependency objects. There were no prebuilt project objects on that path.

The compilation unit was the complete import closure of `MathProofs.C10StrongClique` within the repository, plus the three standalone Lean witnesses from the dossier. The [library index](lean/Mathproofs.lean) imports the C10 entry point. The unrelated library modules are outside this build. The build used direct Lean invocations in dependency order from `lean/`, with `-j4` for individual modules and `-j2` for independent certificate modules in batches of at most four. The source root for each dossier witness was its own directory. The following commands show the options and replay scope.

```bash
exec 9</tmp/math-lean-build.lock
flock -x 9
lean -j4 --trust=0 -DwarningAsError=true -R . -o "$out/$module.olean" "$module.lean"
for family in MathProofs.C10StrongClique MathProofs.C8StrongClique \
    C10CapFourWitness C10CapFiveWitness C10HairyNineWitness
do
    LEAN_NUM_THREADS=3 leanchecker --verbose "$family"
done
```

The replay uses Lean’s kernel against the imports of each individual fresh object. Only the eight C8 modules required by C10 are present in this build. The three standalone witnesses are audited in a separate environment because the library adapts two of them. No CI result is used.

### Fresh build and replay results

The fresh build started at 19:54:17 PST on 15 December 2026 and replay finished at 20:19:49 PST. All five replay commands exited 0. The sets of source modules, successfully built modules, fresh project and dossier objects, audited modules and replayed modules matched exactly, with 291 entries apiece after excluding the three audit probes. Source checksums remained unchanged through replay. The lowest recorded free space before a compilation was 444,233,416,704 bytes.

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, accepted the 291 source modules and all three probes with warnings treated as errors. Across these sources the counts of `sorry`, `admit` and `native_decide` were all zero. The standalone witnesses are unchanged from the preceding verification.

| Scope | Modules | Declarations | Theorems | Local axioms | Nonstandard dependencies |
| --- | ---: | ---: | ---: | ---: | ---: |
| C10 family, including umbrella | 280 | 8,555 | 4,927 | 0 | 0 |
| Imported C8 project modules | 8 | 643 | 419 | 0 | 0 |
| Standalone dossier witnesses | 3 | 122 | 87 | 0 | 0 |
| Sum of module counts | 291 | 9,320 | 5,433 | 0 | 0 |

The union of dependencies in each scope is exactly `propext`, `Classical.choice` and `Quot.sound`. Each of the 56 named C10 results below printed exactly those three axioms. The 13 standalone print commands gave subsets of the same three. The totals count module declarations across separate environments, so a witness adapted into the library and its standalone original each contribute to their respective rows.

### Axiom audit

The probe below counts emitted constants of all kinds, including private declarations and generated auxiliary declarations. A theorem is a constant with kind `thmInfo`. Local axiom declarations and nonstandard transitive dependencies are checked separately. The probe also checks that the number of imported modules in scope matches the source count.

```lean
import MathProofs.C10StrongClique
import Lean.Util.CollectAxioms
def chosen (mod : Lean.Name) : Bool := (`MathProofs.C10StrongClique).isPrefixOf mod
def expected := 280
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
#print axioms C10Profile.Sparse.choose
#print axioms C10Profile.Sparse.exchange
#print axioms C10Profile.Sparse.estimate
#print axioms C10Profile.Sparse.hubs
#print axioms C10Profile.Sparse.budget
#print axioms C10Profile.Sparse.enclose
#print axioms C10Profile.Sparse.carriers
#print axioms C10Profile.Sparse.all
#print axioms C10Profile.Sparse.upper
#print axioms C10Profile.exact_seven
#print axioms C10Profile.exact_eight
#print axioms C10Profile.exact_nine
#print axioms C10Profile.Density.closure
#print axioms C10Profile.Common.five_cover
#print axioms C10Profile.Middle.eleven
#print axioms C10Profile.Middle.eight
#print axioms C10Profile.Middle.fifty_three
#print axioms C10Profile.Middle.cover_ten
#print axioms C10Profile.exact_ten
#print axioms C10Profile.exact_linear
#print axioms C10Profile.Six.contact
#print axioms C10Profile.Six.seven_set
#print axioms C10Profile.Six.extend
#print axioms C10Profile.Six.ten_bound
#print axioms C10Profile.Six.eleven_bound
#print axioms C10Profile.Six.cover
#print axioms C10Profile.Six.block
#print axioms C10Profile.Six.paths
#print axioms C10Profile.Six.fault
#print axioms C10Profile.Six.no_cover
#print axioms C10Profile.Six.no_cover_seven
#print axioms C10Profile.Six.five_pairs
#print axioms C10Profile.exact_six
#print axioms C10Profile.exact_four
#print axioms C10Profile.exact_five
#print axioms C10Profile.middle
#print axioms C10Profile.Common.six_cover
#print axioms C10Profile.exact_tail
#print axioms C10Profile.exact_verified
#print axioms C10Profile.compress
#print axioms C10Profile.no_obstruction
```

For the shared dependencies, use the same imports, the prefix `MathProofs.C8StrongClique` and the expected count 8. For the dossier, replace the project import with imports of `C10CapFourWitness`, `C10CapFiveWitness` and `C10HairyNineWitness`, and use exact module-name membership with the expected count 3. In each additional probe, retain the counting loop and omit the family-specific print commands.

## Paper

The [seventeen-page PDF](preprints/c10-strong-clique/paper.pdf) is generated from [Markdown](preprints/c10-strong-clique/paper.md). Python 3, pycairo 1.25.1, Cairo 1.18.0 and DejaVu fonts were used. Two separate outputs of [the renderer](preprints/c10-strong-clique/render.py) compared byte-for-byte equal. The checked-in PDF has SHA-256 `6d6448807305d61b581b3471901347a9ebbb3dd373403cdfd6341954bbe6529e`. Page 17 summarizes the cases proving the maximum at every cap.
