import Lean.Util.CollectAxioms
import MathProofs.C6Sharp

/-! Check the public statement and audit every declaration in its family. -/

-- Spell out the extremal problem independently of the project's two predicates.
open SimpleGraph in
example (Δ : ℕ) (lo : 5 ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (_ : DecidableRel G.Adj) (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨
          G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} (5 * Δ - 10) :=
  C6Sharp.sharp Δ lo

#check C6Sharp.sharp
#check C6Sharp.upper
#print axioms C6Sharp.sharp
#print axioms C6Sharp.upper
#print axioms C6Skeleton.strong_clique_c6_attains
#print axioms C6Skeleton.strong_clique_c6_upper
#print axioms C6MaxMatching.edge_count_of_maximum
#print axioms C6Skeleton.no_six_pairs
#print axioms C6Skeleton.card_edges_le_of_matching_five
#print axioms C6Skeleton.normalized_support3
#print axioms C6Skeleton.normalized_support4
#print axioms C6Skeleton.count_matching3
#print axioms C6Skeleton.count_matching4
#print axioms C6HairyFiveWitness.c6_free
#print axioms C6HairyFiveWitness.strong
#print axioms C6HairyFiveWitness.attains_lower

open Lean

#eval show CoreM Unit from do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.C6Sharp).isPrefixOf m then
      modules := modules + 1
      for n in data.constNames do
        let some info := env.find? n | throwError "Missing declaration {n} in {m}"
        if info.isTheorem then theorems := theorems + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do
            throwError "{n} in {m} relies on {ax}"
          used := used.insert ax
        checked := checked + 1
      IO.println s!"{m} {data.constNames.size}"
  unless modules == 14 && checked > 0 do
    throwError "Unexpected scope: {modules} modules with {checked} declarations"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} THEOREMS={theorems}"
  IO.println s!"AXIOMS={used.size} NONSTANDARD=0"
