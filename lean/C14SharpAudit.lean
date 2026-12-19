import Lean.Util.CollectAxioms
import MathProofs.C14Sharp

/-! Check the original statement with all predicates expanded, then inspect
every declaration of every imported project module, including private ones. -/
example (Δ : ℕ) (lo : 34 ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 14) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} (13 * Δ - 78) :=
  C14Sharp.sharp_from_34 Δ lo

example (Δ : ℕ) (lo : 26 ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 14) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} (13 * Δ - 78) :=
  C14Sharp.sharp Δ lo

example : IsGreatest (C14Sharp.sizes 34) 364 := C14Sharp.sharp_from_34 34 le_rfl
example : IsGreatest (C14Sharp.sizes 26) 260 := C14Sharp.sharp 26 le_rfl

#check C14Sharp.sharp_from_34
#check C14Sharp.sharp
#check C14Sharp.upper
#check C14Sharp.attains
#print axioms CCKP43.cckp_lemma43_card_le
#print axioms KGen.tutte_berge_exists_strongClique
#print axioms KGLow.woodall_thm4_c2kfree
#print axioms KGen.weighted_cycle_ham_avg
#print axioms KGen.even_weight_cycle_interpolation
#print axioms KGLow.largeT_cpw_bound
#print axioms KGLow.common_neighbors_ge_of_nonadj_sharp
#print axioms KGLow.c2k_of_staircase_simpleCycle_2k
#print axioms KGLow.smallT_refute
#print axioms KGLow.c2kfree_strongClique_le_4k_sub_2
#print axioms C14Sharp.strong_iff
#print axioms C14HairyThirteenWitness.max_degree
#print axioms C14HairyThirteenWitness.edge_count
#print axioms C14HairyThirteenWitness.c14_free
#print axioms C14HairyThirteenWitness.strong
#print axioms C14Sharp.attains
#print axioms C14Sharp.upper
#print axioms C14Sharp.sharp
#print axioms C14Sharp.sharp_from_34

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut decls := 0
  let mut thms := 0
  let mut mods := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs).isPrefixOf name then
      mods := mods + 1
      let before := thms
      for n in data.constNames do
        decls := decls + 1
        if (← getConstInfo n).isTheorem then thms := thms + 1
        if (← getConstInfo n) matches .axiomInfo _ then
          throwError "Project axiom {n}"
        for a in (← collectAxioms n) do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n}"
          unless seen.contains a do seen := seen.push a
      IO.println s!"checked {name} {data.constNames.size} {thms - before}"
  if mods != 50 || decls == 0 then throwError "Expected 50 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
