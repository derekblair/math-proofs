import MathProofs.Erdos151.RamseyTwoStars

/-! The two-center argument needs three Ramsey cutoffs at fixed spacings.
The counting proof uses offset one. The sharper catalogue bounds allow
offset zero without importing any catalogue into the counting proof. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

structure StarCutoffs (V : Type*) (j : ℕ) : Prop where
  seven : ∀ S : Finset V, RamseyOn S (23+j) 7
  eight : ∀ S : Finset V, RamseyOn S (29+j) 8
  nine : ∀ S : Finset V, RamseyOn S (36+j) 9

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Finset V}

theorem StarCutoffs.counting : StarCutoffs V 1 :=
  ⟨ramsey_seven,ramsey_eight_counting,ramsey_nine⟩

/-- A thick edge saves three common neighbors and four retained vertices.
After the two anchors the remaining target is at most eight. -/
theorem uncolored_pair {k m : ℕ} (hk : G.CliqueFree 4) (small : k ≤ 8)
    (ram : ∀ S : Finset V, RamseyOn S m k) (n : m + 2*(k+1) ≤ R.card + 7)
    (c : ¬ ColorableOn G R) : FreeIn G R (k+2) := by
  by_contra bad
  obtain ⟨Q,h,supp⟩ := core_on c
  obtain ⟨v,w,e,thick⟩ := h.thick
  have big := thick.trans (card_le_card (common_subset h supp v w))
  have := degree_cap (k := k+1) hk bad v
  have := degree_cap (k := k+1) hk bad w
  obtain ⟨S,s,l,size,_⟩ := two_anchors h hk supp e
  apply bad
  apply free_two (supp e) (supp e.symm) e.ne s l
  by_cases col : ColorableOn G S
  · exact colored_free (ram S) (by omega) col
  exact small_uncolored hk col small

end Erdos151.ActiveCuts
