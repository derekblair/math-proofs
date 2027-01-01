import MathProofs.HasseJump.SignedSccOrder
import MathProofs.HasseJump.ExpressionAssembly

/-! # Cutting does not increase either minimum palette

Every connected component after the cut is induced in the old Hasse
diagram. Restrict an old optimal term to each component before reusing
the palette. Arbitrary edge deletion would not justify this step.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram
open Targets (Source)
open Frontier.Exact Search

variable (x : Source)

theorem to_component (a : Fin x.1.code.N) :
    label x a.val = label x (Blocks.label (order x) a.val) := by
  let z : Fin (order x).code.N := ⟨_,Blocks.label_lt (order x) a⟩
  have walk (i j : Fin (order x).code.N)
      (h : Relation.TransGen (fun u v => u = v ∨ HasseAdj (order x).code.rel u v) i j) :
      label x i.val = label x j.val := by
    have one (u v : Fin (order x).code.N) (e : u = v ∨ HasseAdj (order x).code.rel u v) :
        label x u.val = label x v.val := by
      rcases e with rfl | uv | vu
      · rfl
      · exact ((cover_iff x u v).mp uv).2
      · exact ((cover_iff x v u).mp vu).2.symm
    induction h with
    | single e => exact one _ _ e
    | tail _ e ih => exact ih.trans (one _ _ e)
  exact walk a z ((Blocks.reached_iff (order x) a z).mp (Blocks.label_mem (order x) a))

theorem local_target (d : Bool) (i : ℕ) (a b : Fin (Parts.part (order x) i).code.N) :
    Profiles.target d x.1 (Parts.name (order x) i a) (Parts.name (order x) i b) ↔
      Profiles.target d (Parts.part (order x) i) a b := by
  have same (u : Fin (Parts.part (order x) i).code.N) :
      label x (Parts.name (order x) i u).val = label x i := by
    rw [to_component x (Parts.name (order x) i u),Parts.name_label]
  have eq := (same a).trans (same b).symm
  refine Iff.trans ?_ (Parts.target_iff (order x) i d a b).symm
  have ab := ((cover_iff x (Parts.name (order x) i a) (Parts.name (order x) i b)).trans
    (and_iff_left eq)).symm
  cases d with
  | true => exact ab
  | false =>
    exact or_congr ab
      ((cover_iff x (Parts.name (order x) i b) (Parts.name (order x) i a)).trans
        (and_iff_left eq.symm)).symm

theorem palette_le (d : Bool) :
    Profiles.width d (order x) ≤ Profiles.width d x.1 := by
  rw [← Parts.palette_eq d (order x),Parts.colours_le_iff]
  have pos := Parts.width_pos x.1 d
  refine ⟨pos,fun i _ => ?_⟩
  apply ((Profiles.original_spec d (Parts.part (order x) i)).2.1 _).mp
  obtain ⟨t,h,_⟩ := (Profiles.original_spec d x.1).2.2
  by_cases live : Nonempty (Fin (Parts.part (order x) i).code.N)
  · obtain ⟨a⟩ := live
    obtain ⟨u,pull,_⟩ := Profiles.trim d (Parts.inj (order x) i) h.1 ⟨a,h.2.1 _⟩
    exact ⟨u,pull.presents h (local_target x d i)⟩
  exact ⟨.empty ⟨0,pos⟩,trivial,fun a => (live ⟨a⟩).elim,fun a => (live ⟨a⟩).elim⟩

end HasseJump.Clique.Active.Scc
