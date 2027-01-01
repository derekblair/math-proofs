import MathProofs.HasseJump.ExpressionExteriorExact

/-! # The numerical table with an arbitrary list of supports

The test already runs on numerical tapes. Only the candidate generator
and stable choice of a shortest passing tape need to commute with coding.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax
open Cuts.Numeric (Masks)
open Profiles (target)

variable (d : Bool) (p : Poset)

def advance (k : ℕ) (rs : List Slot) (b : List Tape) :=
  let ps := Coded.candidates p.code.N k b
  rs.flatMap fun a => Coded.pick (ps.filter (accepts d p a))

def run (D : Masks) (k j : ℕ) : List Tape :=
  (advance d p k (slots D k))^[j] []

def trial (D : Masks) (k : ℕ) :=
  Coded.pick ((run d p D k (horizon p.code.N)).filter (Coded.finish d p.code))

private theorem collect {k : ℕ} (ps : Bank (Fin p.code.N) (Fin k)) (rs : List Slot) :
    (rs.flatMap fun a => Coded.pick ((ps.map named).filter (accepts d p a))) =
      (rs.filterMap (select d p ps)).map named := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [List.flatMap_cons,List.filter_map,Coded.pick_eq,ih,List.filterMap_cons]
    change ((select d p ps a).map named).toList ++ _ = _
    cases select d p ps a <;> rfl

theorem run_eq (D : Masks) (k j : ℕ) :
    run d p D k j = (table d p D k j).map named := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,Function.iterate_succ_apply',← run,ih,advance,Coded.candidates_eq,succ,step]
    exact collect d p _ _

theorem trial_eq (D : Masks) (k : ℕ) :
    trial d p D k = ((find d p D k).map named).toList := by
  have eq : Coded.finish d p.code ∘ (named (n := p.code.N) (k := k)) =
      finalBit d (target d p) := funext (Coded.finish_eq (Saturated.reflects d p))
  rw [trial,run_eq,List.filter_map,eq,Coded.pick_eq,find]

def wins (D : Masks) (k : ℕ) := decide (0 < (trial d p D k).length)

theorem wins_iff (D : Masks) (k : ℕ) :
    wins d p D k = true ↔ AdmitsOn d p D k := by
  rw [← exact_iff,wins,trial_eq]
  cases find d p D k <;> rfl

theorem shortest {D : Masks} {k : ℕ} (h : AdmitsOn d p D k) :
    ∃ t : Term (Fin p.code.N) (Fin k), t.Presents d (target d p) ∧ Guided (Listed D) t ∧
      trial d p D k = [named t] ∧ (named t).length ≤ horizon p.code.N ∧
      ∀ u : Term (Fin p.code.N) (Fin k), Guided (Listed D) u →
        u.Presents d (target d p) → t.nodes ≤ u.nodes := by
  obtain ⟨v,g,a⟩ := h
  obtain ⟨t,e,_⟩ := attain g a
  obtain ⟨pres,guide,len⟩ := found e
  refine ⟨t,pres,guide,by rw [trial_eq,e]; rfl,len,?_⟩
  intro u gu hu
  obtain ⟨w,z,le⟩ := attain gu hu
  exact Option.some.inj (z.symm.trans e) ▸ le

end HasseJump.Clique.Search.Exterior
