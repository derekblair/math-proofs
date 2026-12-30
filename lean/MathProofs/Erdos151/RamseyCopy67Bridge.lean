import MathProofs.Erdos151.RamseyCover97
import MathProofs.Erdos151.RamseySparse94

/-! Separate the unmarked test on a 67-edge cut from the test
on marks at exactly 130. Copy67 is an explicit hypothesis. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open WalkDeficit

def Copy67 : Prop :=
  ∀ {lo hi : ℕ} {X : Point → Finset Point} (r : ResidualGraph lo hi X) (x : Point),
    cut67 r.graph univ x → Contains34 X

section
open ActiveCuts.RowMasks.CutSearch

theorem Copy67.of_cover (h : Positive97.Cover67) : Copy67 := by
  intro lo hi X r v cut
  exact Positive97.from_cover h r v cut

theorem Copy67.of_tests {outside : Family}
    (known : Known Point 7 25 67 (outside ++ Positive97.catalogue.map Prod.fst))
    (negative : outside.all Positive97.other = true)
    (positive : Positive97.catalogue.all Positive97.listed = true) : Copy67 :=
  Copy67.of_cover (Positive97.cover_of_tests (fun h n => h.floor129 n) known negative positive)

end

def Cuts68 (A : SimpleGraph Point) : Prop :=
  ∀ x, (neighborsIn A univ x).card = 8 → 136 ≤ mass A (dual A univ x)

variable {lo hi : ℕ} {X : Point → Finset Point}

theorem Copy67.cuts (test : Copy67) (r : ResidualGraph lo hi X) (out : ¬ Contains34 X) :
    Cuts68 r.graph := by
  intro x d
  have := cuts67 r out x d
  obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
  by_contra! small
  exact out (test r x ⟨d,by omega⟩)

theorem Copy67.lower (test : Copy67) (r : ResidualGraph lo hi X) (out : ¬ Contains34 X) :
    260 ≤ ∑ x, (X x).card := by
  have low := r.thin34.floor129 (by simp)
  obtain ⟨_,even⟩ := mass_even r.graph univ
  by_contra! small
  have m := r.mass_eq
  have many := r.thin34.many_cuts67 (by simp) (by omega) (fun x _ => cuts67 r out x)
  obtain ⟨x,i⟩ := card_pos.mp
    (show 0 < (univ.filter (cut67 r.graph univ)).card by omega)
  exact out (test r x (mem_filter.mp i).2)

/-- At equality the spanning copy uses every edge. -/
theorem Copy67.unique (test : Copy67) (r : ResidualGraph lo hi X)
    (size : (∑ x, (X x).card) = 258) :
    ∃ p : Point ≃ Point, ∀ i j, bitGraph 34 base34 i j = true ↔ p j ∈ X (p i) := by
  have yes : Contains34 X := by
    by_contra out
    have := test.lower r out
    omega
  obtain ⟨p,h⟩ := yes
  have sub : arcs (bitGraph 34 base34) ⊆ arcs (reindexed X p) := by
    rintro ⟨x,y⟩ i
    exact mem_arcs.mpr (decide_eq_true (h x y (mem_arcs.mp i)))
  have eq := eq_of_subset_of_card_le sub (by rw [count_arcs,size,facts34.1] <;> decide)
  refine ⟨p,fun x y => ⟨h x y,fun m => ?_⟩⟩
  have i : (x,y) ∈ arcs (reindexed X p) := mem_arcs.mpr (decide_eq_true m)
  exact mem_arcs.mp (eq.symm.subset i)

theorem loss130 {A : SimpleGraph Point} (h : Thin A univ 8) (m : mass A univ = 260)
    (cuts : Cuts68 A) (x : Point) :
    2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y := by
  have i := mem_univ x
  have size := dual_size (G := A) i
  rw [card_univ,Fintype.card_fin] at size
  have := around h x
  have := h.mass_split i
  have := min_five h x
  have := h.deg i
  rcases (show (neighborsIn A univ x).card = 5 ∨ (neighborsIn A univ x).card = 6 ∨
      (neighborsIn A univ x).card = 7 ∨ (neighborsIn A univ x).card = 8 by omega) with d|d|d|d
  · have := (active_inputs (V := Point)).at28 (h.away i) (by omega)
    omega
  · have := (h.away i).floor84 (by omega)
    omega
  · have := h.seven76 (by simp) i d
    omega
  have := cuts x d
  omega

end Erdos151.MarkSums
