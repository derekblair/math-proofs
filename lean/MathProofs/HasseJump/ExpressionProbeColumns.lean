import MathProofs.HasseJump.ExpressionProbeRankTests

/-! # Exterior columns in vertex order

Masking all columns from a given index onward replaces them by zero.
The resulting cut rank is the dimension of the span of the earlier
columns. Any exterior set spanning the full space suffices for tests.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (S : Finset (Fin n))

def column (x : Fin n) (y : ↥S) : ZMod 2 := if G y.val x then 1 else 0

def before (m : ℕ) := (univ \ S).filter fun x => x.val < m

noncomputable def space (m : ℕ) :=
  Submodule.span (ZMod 2) (column G S '' (↑(before S m) : Set (Fin n)))

noncomputable def dim (m : ℕ) := Module.finrank (ZMod 2) (space G S m)

theorem masked_rank (H : Fin n → Fin n → Prop) [DecidableRel H] (m : ℕ)
    (h : ∀ x ∈ S, ∀ y ∉ S, H x y ↔ y.val < m ∧ G x y) :
    cutRank H S = dim G S m := by
  let M := crossMatrix H S (univ \ S)
  have shape (x : ↥(univ \ S)) :
      M.col x = if x.val.val < m then column G S x.val else 0 := by
    funext y
    have point := h y.val y.property x.val (mem_sdiff.mp x.property).2
    change (if H y.val x.val then (1 : ZMod 2) else 0) = _
    by_cases small : x.val.val < m
    · rw [if_pos small]
      have e : H y.val x.val ↔ G y.val x.val :=
        ⟨fun d => (point.mp d).2,fun d => point.mpr ⟨small,d⟩⟩
      simp only [e,column]
    · rw [if_neg small]
      exact if_neg (fun d => small (point.mp d).1)
  have sp : Submodule.span (ZMod 2) (Set.range M.col) = space G S m := by
    unfold space
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      rw [shape x]
      split
      · rename_i small
        exact Submodule.subset_span ⟨x.val,mem_filter.mpr ⟨x.property,small⟩,rfl⟩
      · exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨outside,small⟩ := mem_filter.mp hx
      exact ⟨⟨x,outside⟩,(shape ⟨x,outside⟩).trans (if_pos small)⟩
  change M.rank = Module.finrank (ZMod 2) (space G S m)
  rw [Matrix.rank_eq_finrank_span_cols,sp]

theorem dim_full : dim G S n = cutRank G S :=
  (masked_rank G S G n fun _ _ y _ => ⟨fun e => ⟨y.isLt,e⟩,fun e => e.2⟩).symm

theorem column_tests (sym : ∀ x y, G x y → G y x) (T : Finset (Fin n))
    (sub : T ⊆ univ \ S)
    (cover : space G S n ≤ Submodule.span (ZMod 2) (column G S '' (↑T : Set (Fin n)))) :
    Tests G S T := by
  let a : ↥T → ↥(univ \ S) := fun z => ⟨z.val,sub z.property⟩
  let M := crossMatrix G S (univ \ S)
  have full : before S n = univ \ S := filter_eq_self.mpr fun x _ => x.isLt
  have sp : Submodule.span (ZMod 2) (Set.range (M.col ∘ a)) =
      Submodule.span (ZMod 2) (Set.range M.col) := by
    apply le_antisymm
    · exact Submodule.span_mono (Set.range_comp_subset_range a M.col)
    · unfold space at cover
      rw [full,Set.image_eq_range,Set.image_eq_range] at cover
      exact cover
  have image : (univ.image fun i => (a i).val) = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    · exact fun hx => mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  rw [← image]
  exact spanning_tests G sym S a sp

end HasseJump.Clique.Search.Probe
