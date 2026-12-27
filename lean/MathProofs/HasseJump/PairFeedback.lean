import MathProofs.HasseJump.Modulator

/-! # Minimum undirected feedback vertex number of the lift

We minimize over all deletion sets, without requiring paired indices.
The parameter is that of the undirected Hasse diagram.
-/

namespace HasseJump
open Finset HasseTreedepth Param

variable {V W : Type*}

noncomputable def feedbackNumber (G : V → V → Prop) :=
  sInf {k : ℕ | ∃ A : Finset V, ForestAfter G A ∧ A.card = k}

theorem feedback_le {G : V → V → Prop} {A : Finset V} (h : ForestAfter G A) :
    feedbackNumber G ≤ A.card :=
  Nat.sInf_le (s := {k | ∃ s, ForestAfter G s ∧ s.card = k}) ⟨A,h,rfl⟩

theorem feedback_attained [Fintype V] (G : V → V → Prop) :
    ∃ A, ForestAfter G A ∧ A.card = feedbackNumber G := by
  have all : ForestAfter G univ := by
    intro s hs live
    obtain ⟨x,hx⟩ := hs
    exact (live x hx (mem_univ x)).elim
  exact csInf_mem (s := {k : ℕ | ∃ A, ForestAfter G A ∧ A.card = k})
    ⟨_,univ,all,rfl⟩

theorem feedback_relabel [Fintype V] [Fintype W] (f : W ≃ V)
    {G : V → V → Prop} {H : W → W → Prop} (he : ∀ x y, H x y ↔ G (f x) (f y)) :
    feedbackNumber H = feedbackNumber G := by
  apply le_antisymm
  · obtain ⟨A,h,e⟩ := feedback_attained G
    have mem (x : W) : x ∈ A.map f.symm.toEmbedding ↔ f x ∈ A := by
      obtain ⟨y,rfl⟩ := f.symm.surjective x
      rw [Equiv.apply_symm_apply]
      exact mem_map' (f := f.symm.toEmbedding)
    refine (feedback_le (ForestAfter.pull f mem he h)).trans_eq ?_
    rw [card_map,e]
  · obtain ⟨B,h,e⟩ := feedback_attained H
    have mem (x : W) : x ∈ B ↔ f x ∈ B.map f.toEmbedding :=
      (mem_map' (f := f.toEmbedding)).symm
    refine (feedback_le ((forest_relabel f mem he).mp h)).trans_eq ?_
    rw [card_map,e]

theorem feedback_pairs [Fintype V] (r : V → V → Prop) [IsStrictOrder V r] :
    let u := feedbackNumber (HasseAdj r)
    let v := feedbackNumber (PairGraph.lifted r)
    u ≤ v ∧ v ≤ 2*u := by
  classical
  constructor
  · obtain ⟨B,h,e⟩ := feedback_attained (PairGraph.lifted r)
    have proj : ForestAfter (HasseAdj r) (B.image Prod.fst) :=
      h.project_pairs (fun _ hx => mem_image_of_mem _ hx)
    exact (feedback_le proj).trans (card_image_le.trans_eq e)
  · obtain ⟨A,h,e⟩ := feedback_attained (HasseAdj r)
    refine (feedback_le h.lift).trans_eq ?_
    rw [card_product,card_univ,Fintype.card_bool,e,Nat.mul_comm]

theorem feedback_liftCode (P : PosetCode) (h : P.IsPoset) :
    let u := feedbackNumber (HasseAdj P.rel)
    let v := feedbackNumber (HasseAdj (liftCode P).rel)
    u ≤ v ∧ v ≤ 2*u := by
  have : IsStrictOrder _ P.rel := h
  have same : feedbackNumber (HasseAdj (liftCode P).rel) =
      feedbackNumber (PairGraph.lifted P.rel) :=
    feedback_relabel (copyE P).symm (copy_adj P)
  have bounds := feedback_pairs P.rel
  exact ⟨bounds.1.trans (le_of_eq same.symm), (le_of_eq same).trans bounds.2⟩

end HasseJump
