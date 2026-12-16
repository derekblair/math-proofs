import Lean.Util.CollectAxioms
import MathProofs.C12Sharp

/-! Check the original statement with all predicates expanded, then inspect
every declaration of every imported project module, including private ones. -/
example (Δ : ℕ) (lo : 27 ≤ Δ) :
    IsGreatest {m : ℕ |
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
        (F : Finset (Sym2 V)),
        (∀ v, G.degree v ≤ Δ) ∧
        (¬ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 12) ∧
        F ⊆ G.edgeFinset ∧
        (∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
          a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) ∧
        F.card = m} (11 * Δ - 55) :=
  C12Sharp.sharp_from_27 Δ lo

example : IsGreatest (C12Sharp.sizes 27) 242 := C12Sharp.sharp_from_27 27 le_rfl
example : IsGreatest (C12Sharp.sizes 22) 187 := C12Sharp.sharp 22 le_rfl

#check C12Sharp.sharp_from_27
#check C12Sharp.sharp
#check C12Sharp.upper
#check C12Sharp.attains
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
#print axioms C12Sharp.strong_iff
#print axioms C12HairyElevenWitness.max_degree
#print axioms C12HairyElevenWitness.edge_count
#print axioms C12HairyElevenWitness.c12_free
#print axioms C12HairyElevenWitness.strong
#print axioms C12Sharp.attains
#print axioms C12Sharp.upper
#print axioms C12Sharp.sharp
#print axioms C12Sharp.sharp_from_27
#print axioms C12Sharp.Small.no_cycle_of_small_order
#print axioms C12Sharp.Small.ball_bound
#print axioms C12Sharp.Small.sharp_zero
#print axioms C12Sharp.Small.sharp_one
#print axioms C12Sharp.Small.sharp_two
#print axioms C12Sharp.Small.cap3
#print axioms C12Sharp.Small.cap4
#print axioms C12Sharp.Small.cap5
#print axioms C12Sharp.Small.cap6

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
        for a in (← collectAxioms n) do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n}"
          unless seen.contains a do seen := seen.push a
      IO.println s!"checked {name} {data.constNames.size} {thms - before}"
  if mods == 0 || decls == 0 then throwError "No project declarations found"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
