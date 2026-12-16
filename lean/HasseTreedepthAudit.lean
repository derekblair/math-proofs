import Lean.Util.CollectAxioms
import MathProofs.HasseTreedepth

/-! Check the headline with equitable coloring and the prime window written out, check the
definitions of linear extensions, treedepth, Hasse diagrams and height, then inspect every
declaration of every imported project module, including private ones. -/

open HasseTreedepth Finset

universe u

example {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r d : ℕ) (hr : 0 < r) (hd : TreedepthLE G.Adj d) :
    ((∃ c : V → Fin r, (∀ v w, G.Adj v w → c v ≠ c w) ∧
        ∀ i j, (univ.filter fun v => c v = i).card ≤ (univ.filter fun v => c v = j).card + 1) ↔
      ∃ p : ℕ, p.Prime ∧ redBase G r < p ∧ p ≤ (32 * (redBase G r + 1)) ^ 4 ∧
        ¬ p ∣ extCount (redLt G r p) (univ : Finset (RedPoset G r p))) ∧
    redBase G r ≤ (Fintype.card V + r + 1) ^ 4 ∧
    ∀ p : ℕ, IsStrictOrder (RedPoset G r p) (redLt G r p) ∧
      TreedepthLE (HasseAdj (redLt G r p)) (r * max d (r - 1) + 2 * r + 6) ∧
      HeightLE (redLt G r p) (3 * r + 9) ∧
      Fintype.card (RedPoset G r p) ≤ (Fintype.card V + r + 2) ^ 4 * (p + 1) :=
  hasseTreedepth_reduction G r hr hd

/-- Linear extensions of `S`: duplicate-free lists with the elements of `S` that never place `b`
before `a` when `a < b`. -/
example {X : Type u} [DecidableEq X] (lt : X → X → Prop) (S : Finset X) (w : List X) :
    w ∈ exts lt S ↔ w.Nodup ∧ (∀ x, x ∈ w ↔ x ∈ S) ∧ w.Pairwise fun a b => ¬ lt b a :=
  mem_exts

example {X : Type u} [DecidableEq X] (lt : X → X → Prop) (S : Finset X) :
    extCount lt S = (exts lt S).card := rfl

example {X : Type u} (adj : X → X → Prop) (d : ℕ) :
    TreedepthLE adj d ↔ Nonempty (ElimForest X adj d) := Iff.rfl

example {X : Type u} (parent : X → Option X) (x y : X) :
    Anc parent x y ↔ Relation.ReflTransGen (fun a b => parent a = some b) x y := Iff.rfl

example {X : Type u} (lt : X → X → Prop) (x y : X) :
    HasseAdj lt x y ↔ (lt x y ∧ ∀ z, lt x z → ¬ lt z y) ∨ (lt y x ∧ ∀ z, lt y z → ¬ lt z x) :=
  Iff.rfl

example {X : Type u} (lt : X → X → Prop) (h : ℕ) :
    HeightLE lt h ↔
      ∀ S : Finset X, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → lt a b ∨ lt b a) → S.card ≤ h := Iff.rfl

/-- Treedepth is not vacuous: a graph without edges has treedepth at most one. -/
example (n : ℕ) : TreedepthLE (⊥ : SimpleGraph (Fin n)).Adj 1 :=
  ⟨{ parent := fun _ => none
     depth := fun _ => 1
     depth_root := fun _ _ => rfl
     depth_parent := fun _ y h => absurd h.symm (Option.some_ne_none y)
     depth_le := fun _ => le_rfl
     comparable := fun _ _ h => h.elim }⟩

#print HasseTreedepth.ElimForest
#check HasseTreedepth.hasseTreedepth_reduction
#check HasseTreedepth.exists_equitable_iff_exists_prime
#check HasseTreedepth.treedepthLE_redLt
#check HasseTreedepth.exists_equitable_iff
#check HasseTreedepth.treedepthLE_hasse
#check HasseTreedepth.extCount_residue
#print axioms HasseTreedepth.prime_dvd_extCount_of_stick
#print axioms HasseTreedepth.extCount_blocks_mod
#print axioms HasseTreedepth.color_level
#print axioms HasseTreedepth.vertex_level
#print axioms HasseTreedepth.edge_level
#print axioms HasseTreedepth.extCount_residue
#print axioms HasseTreedepth.exists_prime_not_dvd
#print axioms HasseTreedepth.exists_coloring_iff_exists_prime
#print axioms HasseTreedepth.gen_of_covers
#print axioms HasseTreedepth.treedepthLE_hasse
#print axioms HasseTreedepth.heightLE_gadget
#print axioms HasseTreedepth.exists_equitable_iff
#print axioms HasseTreedepth.treedepthLE_pad
#print axioms HasseTreedepth.exists_equitable_iff_exists_prime
#print axioms HasseTreedepth.treedepthLE_redLt
#print axioms HasseTreedepth.redBase_le
#print axioms HasseTreedepth.card_redPoset_le
#print axioms HasseTreedepth.hasseTreedepth_reduction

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
  if mods != 18 || decls == 0 then throwError "Expected 18 project modules, found {mods}"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
