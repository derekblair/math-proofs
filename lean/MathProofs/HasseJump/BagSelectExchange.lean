import MathProofs.HasseJump.BagGuideSelect
import MathProofs.HasseJump.BagSelectFatness
import Mathlib.Data.Finset.BooleanAlgebra

/-! # Paying for the extension of a separator to the root

At a bag Z, suppose T is the region below the bag, away from the terminals,
and Z covers the edges leaving T. To pay for H, the new separator names
at the bag, move T to the opposite side and replace H by the open names
of Z on the first side. Minimality pays for H on that side. Reversing the
separation gives the other inequality, without choosing disjoint paths.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness
open Finset

variable {n w : ℕ} {G : Fin n → Fin n → Bool} {A B C D X T Z H W : Area n}

/-- The two sets of terminals may meet the separator. -/
def Separates (G : Fin n → Fin n → Bool) (A B D X : Area n) :=
  Guards G D X ∧ A ⊆ D ∪ X ∧ B ⊆ Dᶜ ∪ X

/-- Minimize over both the separating set and the assignment of sides,
requiring the common terminals C to stay in the separator. -/
def Minimum (G : Fin n → Fin n → Bool) (A B C D X : Area n) :=
  C ⊆ X ∧ Separates G A B D X ∧
    ∀ D' X' : Area n, C ⊆ X' → Separates G A B D' X' → X.card ≤ X'.card

theorem Separates.flip (s : Separates G A B D X) (sym : ∀ u v, G u v = G v u) :
    Separates G B A Dᶜ X := by
  refine ⟨?_, s.2.2, by rw [compl_compl]; exact s.2.1⟩
  intro u hu v hv e
  exact (s.1 v (notMem_compl.mp hv) u (mem_compl.mp hu) ((sym u v) ▸ e)).symm

theorem Minimum.flip (m : Minimum G A B C D X) (sym : ∀ u v, G u v = G v u) :
    Minimum G B A C Dᶜ X :=
  ⟨m.1, m.2.1.flip sym, fun _ _ c s => m.2.2 _ _ c (s.flip sym)⟩

theorem Separates.exchange (s : Separates G A B D X) (sym : ∀ u v, G u v = G v u)
    (guardT : Guards G T Z) (atop : Disjoint A T) (btop : Disjoint B T)
    (below : H ⊆ T) (hz : Disjoint H Z) :
    Separates G A B (D \ T) ((X \ H) ∪ ((Z ∩ D) \ X)) := by
  have keep : ∀ x ∉ T, x ∈ X → x ∈ (X \ H) ∪ ((Z ∩ D) \ X) :=
    fun _ out m => mem_union_left _ (mem_sdiff.mpr ⟨m, fun h => out (below h)⟩)
  have pay : ∀ x ∈ Z, x ∈ D → x ∈ (X \ H) ∪ ((Z ∩ D) \ X) := by
    intro x z d
    by_cases m : x ∈ X
    · exact mem_union_left _ (mem_sdiff.mpr ⟨m, disjoint_right.mp hz z⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨z, d⟩, m⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨xd, xt⟩ := mem_sdiff.mp hx
    by_cases yt : y ∈ T
    · rcases guardT y yt x xt ((sym x y) ▸ e) with yz | xz
      · by_cases yd : y ∈ D
        · exact Or.inr (pay y yz yd)
        exact (s.1 x xd y yd e).imp (keep x xt)
          (fun m => mem_union_left _ (mem_sdiff.mpr ⟨m, disjoint_right.mp hz yz⟩))
      exact Or.inl (pay x xz xd)
    exact (s.1 x xd y (fun d => hy (mem_sdiff.mpr ⟨d, yt⟩)) e).imp (keep x xt) (keep y yt)
  · intro x a
    have out := disjoint_left.mp atop a
    exact mem_union.mpr ((mem_union.mp (s.2.1 a)).imp
      (fun d => mem_sdiff.mpr ⟨d, out⟩) (keep x out))
  intro x b
  exact mem_union.mpr ((mem_union.mp (s.2.2 b)).imp
    (fun d => mem_compl.mpr fun k => mem_compl.mp d (mem_sdiff.mp k).1)
    (keep x (disjoint_left.mp btop b)))

theorem Minimum.exchange_left (m : Minimum G A B C D X) (sym : ∀ u v, G u v = G v u)
    (guardT : Guards G T Z) (atop : Disjoint A T) (btop : Disjoint B T)
    (below : H ⊆ X ∩ T) (hc : Disjoint H C) (hz : Disjoint H Z) :
    H.card ≤ ((Z ∩ D) \ X).card := by
  have cut := m.2.1.exchange sym guardT atop btop (below.trans inter_subset_right) hz
  have forced : C ⊆ (X \ H) ∪ ((Z ∩ D) \ X) := fun _ c =>
    mem_union_left _ (mem_sdiff.mpr ⟨m.1 c, disjoint_right.mp hc c⟩)
  have cost := (m.2.2 _ _ forced cut).trans (card_union_le _ _)
  have size := card_sdiff_add_card_eq_card (below.trans inter_subset_left)
  omega

theorem Minimum.exchange (m : Minimum G A B C D X) (sym : ∀ u v, G u v = G v u)
    (guardT : Guards G T Z) (atop : Disjoint A T) (btop : Disjoint B T)
    (below : H ⊆ X ∩ T) (hc : Disjoint H C) (hz : Disjoint H Z) :
    H.card ≤ ((Z ∩ D) \ X).card ∧ H.card ≤ ((Z \ D) \ X).card := by
  refine ⟨m.exchange_left sym guardT atop btop below hc hz, ?_⟩
  rw [Finset.sdiff_eq_inter_compl Z D]
  exact (m.flip sym).exchange_left sym guardT btop atop below hc hz

theorem separator_size (cx : C ⊆ X) (hx : H ⊆ X) (hz : Disjoint H Z) :
    (Z ∩ X).card + H.card ≤ C.card + (X \ C).card := by
  have size := card_le_card (union_subset (show Z ∩ X ⊆ X from inter_subset_right) hx)
  have off : Disjoint (Z ∩ X) H := disjoint_left.mpr fun _ z =>
    disjoint_right.mp hz (mem_inter.mp z).1
  rw [card_union_of_disjoint off] at size
  have total := card_sdiff_add_card_eq_card cx
  omega

theorem Minimum.bounds (m : Minimum G A B C D X) (sym : ∀ u v, G u v = G v u)
    (guardT : Guards G T Z) (atop : Disjoint A T) (btop : Disjoint B T)
    (below : H ⊆ X ∩ T) (hc : Disjoint H C) (hz : Disjoint H Z)
    (gap : C.card + 2*(X \ C).card < w) :
    Bounds ((Z ∩ D) \ X).card ((Z \ D) \ X).card (Z ∩ X).card H.card w C.card (X \ C).card := by
  obtain ⟨left, right⟩ := m.exchange sym guardT atop btop below hc hz
  have hx := below.trans inter_subset_left
  exact ⟨left, right, card_le_card (fun _ h => mem_sdiff.mpr ⟨hx h, disjoint_left.mp hc h⟩),
    separator_size m.1 hx hz, gap⟩

theorem bag_parts (Z D X : Area n) :
    Z.card = ((Z ∩ D) \ X).card + ((Z \ D) \ X).card + (Z ∩ X).card := by
  have split := card_sdiff_add_card_inter (Z \ X) D
  have left : (Z \ X) ∩ D = (Z ∩ D) \ X := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have right : (Z \ X) \ D = (Z \ D) \ X := by
    ext x
    simp only [mem_sdiff]
    tauto
  rw [left, right] at split
  have total := card_sdiff_add_card_inter Z X
  omega

/-- The root shrinks on both sides even for unequal terminal counts. -/
theorem Minimum.root (m : Minimum G A B C D X) (common : C ⊆ W)
    (left : A ⊆ W \ C) (right : B ⊆ W \ C)
    (a : (X \ C).card < A.card) (b : (X \ C).card < B.card)
    (hz : Disjoint H W) (hx : H ⊆ X) :
    ((W ∩ D) \ X).card + (W ∩ X).card + H.card < W.card ∧
      ((W \ D) \ X).card + (W ∩ X).card + H.card < W.card := by
  have sub : C ⊆ W ∩ X := fun _ h => mem_inter.mpr ⟨common h, m.1 h⟩
  have terminals (P R : Area n) (top : P ⊆ W \ C) (side : P ⊆ R ∪ X) :
      P.card ≤ ((W ∩ R) \ X).card + ((W ∩ X).card - C.card) := by
    have inc : P ⊆ ((W ∩ R) \ X) ∪ ((W ∩ X) \ C) := by
      intro x h
      obtain ⟨w, c⟩ := mem_sdiff.mp (top h)
      by_cases z : x ∈ X
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨w, z⟩, c⟩)
      exact mem_union_left _ (mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨w, (mem_union.mp (side h)).resolve_right z⟩, z⟩)
    rw [← card_sdiff_of_subset sub]
    exact (card_le_card inc).trans (card_union_le _ _)
  have side := terminals B _ right m.2.1.2.2
  rw [← Finset.sdiff_eq_inter_compl W D] at side
  exact root_shrinks (bag_parts W D X) (card_le_card sub) (separator_size m.1 hx hz)
    (Nat.lt_succ_self _) (Nat.succ_le_of_lt (a.trans_le (terminals A _ left m.2.1.2.1)))
    (Nat.succ_le_of_lt (b.trans_le side))

end HasseJump.Frontier.Detour.Select.Fatness
