# Erdős #902: Paley-deletion repair radius

**[PROVED]** `PaleyRepair.headline` in [PaleyRepair/Main.lean](../MathProofs/Erdos902/PaleyRepair/Main.lean) is kernel-checked. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`, and it uses no `sorry` and no `native_decide`. It states that, for every vertex `v` of the Paley tournament of order 67, no tournament obtained from `P₆₇ − v` by reversing at most 20 arcs has Schütte's property `S₄`.

The statement and its definitions are in [PaleyRepair/Statement.lean](../MathProofs/Erdos902/PaleyRepair/Statement.lean). That file contains only these definitions and the membership lemma `mem_reversedArcs`, written with `ZMod 67`, `IsSquare`, `Finset` and cardinalities. The [preprint](../../preprints/erdos-902-paley67-repair/) gives the proof, and `VERIFY-301.md` at the repository root records the build, axiom and replay evidence.

## Proof map

All modules are in `lean/MathProofs/Erdos902/` and are built by the default target (through `Mathproofs.lean`).

| Module | Role |
|---|---|
| `PaleyRepair/Statement` | Public definitions (`paley`, `IsTournament`, `HasSchutte`, `reversedArcs`, `paleyDel`) and `Headline` |
| `PaleyRepair/Kernel`, `PaleyRepair/Model` | Boolean scan combinators; bitmask model of `P₆₇` and of `T = P₆₇ − 66`, identified with `paley` (`T_iff_paley`) |
| `PaleyRepair/PaleyS4` | `paley_hasSchutte4`: `P₆₇` has `S₄` (all C(67,4) four-sets checked by the kernel) |
| `PaleyRepair/Holes` | `holes_card`, `mem_holes_iff`, `subset_A_of_mem_holes`: exactly 330 holes, all inside `A = N⁺(66)` |
| `PaleyRepair/Symmetry`, `PaleyRepair/Transport` | Multiplier automorphisms, transitive on `A` and on `B` (`exists_auto`); transport of tournaments, `S₄` and reversal counts along bijections |
| `PaleyRepair/Trie`, `PaleyRepair/Cover`, `PaleyRepair/Profile` | `profile_bound`: per-centre coverage is at most `tableA`/`tableB` for gains up to 15 |
| `CoverBudget` | `no_cover330_from_table`: the coverage-budget (knapsack) lemma |
| `PaleyRepair/Relaxation` | `exists_big_gain`: in a repair with `S₄`, some centre has at least 16 reversed arcs |
| `PaleyRepair/Search` | Certificate checker `checkCert` (five-dominator triple cuts; branching on 4-sets) and `checkCert_sound` |
| `PaleyRepair/Certificates` | The 18 residual seeds, each refuted by a kernel-checked certificate |
| `PaleyRepair/Main` | `no_repair_fin66` and `headline`, via translation `P₆₇ − v ≅ P₆₇ − 66` |

Every finite check is proved by kernel evaluation (`decide`, with `+kernel` for the large ones). The literal tables and certificates were produced by untrusted scripts in the preprint folder (`lean_literals.py`, `lean_cert_search.cc`, `lean_certs.py`), and the kernel re-checks them. The original external replay (`replay.sh`, 19 seeds) is kept as independent evidence and is not used by the Lean proof.

## Scope

This is a local statement about `P₆₇ − v` and reversal sets of size at most 20. It does not determine the unrestricted order-66 existence question, gives no bound on `f(4)`, and says nothing about larger radii.
