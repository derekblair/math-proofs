import MathProofs.HasseJump.SignedIntervalCuts

/-! # Thinned treewidth from the original palette and the new biclique side -/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram Finset
open Targets (Source)

variable (x : Source) {K : Type} [DecidableEq K] [Fintype K] {d : ℕ}

private local instance cut_dec : DecidableEq (Dag.Profile (Mark K)) :=
  letI : DecidableEq (Mark K) := inferInstance
  inferInstanceAs (DecidableEq (Mark K × Finset (Mark K) × Finset (Mark K)))

theorem cut_bags (pos : 0 < d)
    (small : Biclique.Thin (V := Fin x.1.code.N) (HasseAdj (thin x).code.rel) d)
    {t : Term (Fin x.1.code.N) K} (h : t.Context true (Covers x.1.code.rel)) :
    Biclique.Ready (V := Fin x.1.code.N) (HasseAdj (thin x).code.rel) d (cut x t) := by
  have symm : ∀ i j : Fin x.1.code.N,
      HasseAdj (thin x).code.rel i j → HasseAdj (thin x).code.rel j i :=
    fun _ _ e => Or.symm e
  induction t with
  | empty i =>
    exact Biclique.base small (cut_twins x _ h.outside)
      (by rw [cut_verts,Term.verts,card_empty]; exact Nat.zero_le _)
  | leaf a i =>
    exact Biclique.base small (cut_twins x _ h.outside)
      (by rw [cut_verts,Term.verts,card_singleton]; exact pos)
  | link i j t ih =>
    refine Biclique.unary symm small (cut_twins x _ h.outside) (cut_twins x _ h.link.outside)
      ?_ ?_ (zeroMark i,∅,∅) (ih h.link)
    · simp only [cut_verts,Term.verts]
    exact cut_grow x t (u := .link i j t) (f := id) h.link.outside
      (fun _ m => m) (fun _ _ => rfl) d
  | paint i j t ih =>
    refine Biclique.unary symm small (cut_twins x _ h.outside) (cut_twins x _ h.paint.outside)
      ?_ ?_ (zeroMark i,∅,∅) (ih h.paint)
    · simp only [cut_verts,Term.verts]
    exact cut_grow x t (u := .paint i j t) (f := Term.recode i j) h.paint.outside
      (fun _ m => m) (fun _ _ => rfl) d
  | fork l r il ir =>
    have dis : ∀ a ∈ l.verts, a ∉ r.verts := h.valid.2.2
    refine Biclique.step symm small (cut_twins x _ h.outside) (cut_twins x _ h.left.outside)
      (cut_twins x _ h.right.outside) ?_ ?_ ?_ ?_ (il h.left) (ir h.right)
    · simp only [cut_verts,Term.verts]
    · rw [cut_verts,cut_verts]
      exact dis
    · exact cut_grow x l (u := .fork l r) (f := id) h.left.outside
        (fun _ m => mem_union_left _ m) (fun _ m => by simp [Term.color,m]) d
    · exact cut_grow x r (u := .fork l r) (f := id) h.right.outside
        (fun _ m => mem_union_right _ m)
        (fun a m => by simp [Term.color,show a ∉ l.verts from fun b => dis a b m]) d

def profiles (k : ℕ) := k * 4^k

theorem profile_card (A : Type) [Fintype A] :
    Fintype.card (Dag.Profile A) = profiles (Fintype.card A) := by
  simp only [Dag.Profile,Fintype.card_prod,Fintype.card_finset,profiles]
  rw [← mul_pow] <;> rfl

def colors (k : ℕ) := profiles (profiles (4*k) * 8)

theorem colors_card (k : ℕ) :
    Fintype.card (Dag.Profile (Mark (Hue (Fin k)))) = colors k := by
  rw [profile_card,colors]
  apply congrArg profiles
  unfold Mark
  rw [Fintype.card_prod,profile_card,palette_card]
  simp only [Fintype.card_prod,Fintype.card_bool] <;> rfl

theorem width_thin (pos : 0 < d) (small : Biclique.Thin (HasseAdj (thin x).code.rel) d) :
    treewidth (HasseAdj (thin x).code.rel) ≤
      Biclique.limit (colors (Search.coverWidth x.1)) d - 1 := by
  have : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  obtain ⟨_,_,t,ht,_⟩ := Search.cover_spec x.1
  have h := (orient_correct (lt := x.1.code.rel) ht).1
  let w := cut x (orient x.1.code.rel t)
  obtain ⟨T,full,_,size⟩ := cut_bags x pos small h.context
  have span : Biclique.core d w ∪
      Biclique.rim (V := Fin x.1.code.N) (HasseAdj (thin x).code.rel) d w = univ := by
    refine eq_univ_of_forall fun a => Biclique.local_mem ?_
    unfold w
    rw [cut_verts]
    exact h.2.1 a
  rw [span] at full
  rw [← colors_card]
  have ok : Frontier.BagTree.Valid (HasseAdj (thin x).code.rel) T
      (Biclique.limit (Fintype.card (Dag.Profile (Mark (Hue (Fin (Search.coverWidth x.1)))))) d - 1) :=
    ⟨full,fun p => (size p).trans (by omega)⟩
  exact Nat.sInf_le (s := {v | TreewidthLE (HasseAdj (thin x).code.rel) v}) ok.treewidth

end HasseJump.Clique.Active.Interval
