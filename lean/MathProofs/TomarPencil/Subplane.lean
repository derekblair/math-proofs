import MathProofs.TomarPencil.Incidence

/-! Closed thirteen-point subsets and the exact contribution of a spread to each. -/
namespace TomarPencil.Arc
open Finset

variable {P L : Type*} [DecidableEq P] (A : Arc P L) {p : P} {l : L} {X : Finset P}

/-- Pair closure in the four-point design. -/
structure Closed (X : Finset P) : Prop where
  sub : X ⊆ A.K
  size : X.card = 13
  close : ∀ l ∈ A.sec, 2 ≤ (A.pts l ∩ X).card → A.block l ⊆ X

theorem trace_full (hs : X ⊆ A.K) (hl : l ∈ A.sec) (h : A.block l ⊆ X) :
    (A.pts l ∩ X).card = 4 := by
  have e : A.pts l ∩ X = A.block l :=
    Subset.antisymm (inter_subset_inter_left hs) (subset_inter inter_subset_left h)
  exact e ▸ A.block_card hl

theorem pencil_mass (hs : X ⊆ A.K) (hp : p ∉ X) :
    ∑ l ∈ A.pencil p, (A.pts l ∩ X).card = X.card := by
  have H (q) (hq : q ∈ X) : ((A.pencil p).filter fun l => q ∈ A.pts l).card = 1 := by
    apply unique_card
    simp only [mem_filter]
    exact A.pencil_hit (hs hq) (by rintro rfl; contradiction)
  calc
    _ = ∑ q ∈ X, ((A.pencil p).filter fun l => q ∈ A.pts l).card := by
      simp_rw [inter_comm _ X, ← filter_mem_eq_inter, card_filter]
      rw [sum_comm]
    _ = _ := by simp [sum_congr rfl H]

theorem trace_one (hX : A.Closed X) (hl : l ∈ A.sec) (ho : ¬ A.block l ⊆ X) :
    (A.pts l ∩ X).card = 1 := by
  obtain ⟨x, hx, hn⟩ := not_subset.mp ho
  obtain ⟨hxl,hxk⟩ := A.mem_block.mp hx
  have mem : l ∈ A.pencil x := A.mem_pencil.mpr ⟨hl,hxl⟩
  have bound (m) (hm : m ∈ A.pencil x) : (A.pts m ∩ X).card ≤ 1 := by
    obtain ⟨hs, hxm⟩ := A.mem_pencil.mp hm
    by_contra! h
    exact hn (hX.close m hs h (A.mem_block.mpr ⟨hxm,hxk⟩))
  apply le_antisymm (bound l mem)
  by_contra! h
  have lt : (∑ m ∈ A.pencil x, (A.pts m ∩ X).card) < ∑ _m ∈ A.pencil x, 1 :=
    sum_lt_sum bound ⟨l,mem,h⟩
  rw [A.pencil_mass hX.sub hn, hX.size, sum_const, A.pencil_in hxk] at lt
  simp at lt

theorem trace_weight (hX : A.Closed X) (hl : l ∈ A.sec) :
    (A.pts l ∩ X).card = 1 + 3 * (if A.block l ⊆ X then 1 else 0) := by
  split
  · exact A.trace_full hX.sub hl ‹_›
  · simpa using A.trace_one hX hl ‹_›

/-- Every outside point lies on exactly one extended subplane line. -/
theorem one_inside (hX : A.Closed X) (hp : p ∉ A.K) :
    ((A.pencil p).filter fun l => A.block l ⊆ X).card = 1 := by
  have m := A.pencil_mass hX.sub (show p ∉ X from fun h => hp (hX.sub h))
  rw [sum_congr rfl (fun l hl => A.trace_weight hX (A.mem_pencil.mp hl).1),
    sum_add_distrib, ← mul_sum, sum_const, A.pencil_out hp, hX.size] at m
  simp at m
  omega

end TomarPencil.Arc
