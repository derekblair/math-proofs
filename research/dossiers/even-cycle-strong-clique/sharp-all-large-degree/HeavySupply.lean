import TwoStarCycle

namespace StrongCliqueWeighted

variable {W : Type*}

/-- Distinct heavy roots of a strong clique have enough common ambient
neighbors outside the matching, unless they are already adjacent. -/
theorem common_neighbors_of_two_heavy (G : SimpleGraph W)
    (u v : W) (Z X Y : Finset W) (k : ℕ) (hk : 3 ≤ k)
    (huv : u ≠ v) (hu : u ∉ Z) (hv : v ∉ Z) (hnot : ¬ G.Adj u v)
    (hxsub : X ⊆ Z) (hysub : Y ⊆ Z)
    (hx : 2*k-2 ≤ X.card) (hy : 2*k-2 ≤ Y.card)
    (hX : ∀ x ∈ X, G.Adj u x) (hY : ∀ y ∈ Y, G.Adj v y)
    (hstrong : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y →
      G.Adj u v ∨ G.Adj u y ∨ G.Adj x v ∨ G.Adj x y)
    (hno : ¬ ∃ a : W, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 2*k) :
    ∃ C : Finset W, k ≤ C.card ∧
      ∀ z ∈ C, z ∈ Z ∧ G.Adj u z ∧ G.Adj z v := by
  classical
  let C := Z.filter (fun z ↦ G.Adj u z ∧ G.Adj z v)
  by_cases hc : k ≤ C.card
  · exact ⟨C, hc, fun z hz ↦ Finset.mem_filter.mp hz⟩
  let IX := C ∩ X
  let IY := C ∩ Y
  let XX := X \ IX
  let YY := Y \ IY
  have hIX : IX ⊆ X := Finset.inter_subset_right
  have hIY : IY ⊆ Y := Finset.inter_subset_right
  have hIxC : IX.card ≤ C.card := Finset.card_le_card Finset.inter_subset_left
  have hIyC : IY.card ≤ C.card := Finset.card_le_card Finset.inter_subset_left
  have hXX : k-1 ≤ XX.card := by
    change k-1 ≤ (X \ IX).card
    rw [Finset.card_sdiff_of_subset hIX]
    omega
  have hYY : k-1 ≤ YY.card := by
    change k-1 ≤ (Y \ IY).card
    rw [Finset.card_sdiff_of_subset hIY]
    omega
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hXX
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq hYY
  have hAX : A ⊆ X := fun z hz ↦ (Finset.mem_sdiff.mp (hA hz)).1
  have hBY : B ⊆ Y := fun z hz ↦ (Finset.mem_sdiff.mp (hB hz)).1
  have hAex : ∀ x ∈ A, ¬G.Adj x v := by
    intro x ha hadj
    have hh := Finset.mem_sdiff.mp (hA ha)
    exact hh.2 (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hxsub hh.1, hX x hh.1, hadj⟩, hh.1⟩)
  have hBex : ∀ y ∈ B, ¬G.Adj u y := by
    intro y hb hadj
    have hh := Finset.mem_sdiff.mp (hB hb)
    exact hh.2 (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hysub hh.1, hadj, (hY y hh.1).symm⟩, hh.1⟩)
  have hdis : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    intro a ha b hb heq
    subst b
    exact hBex a hb (hX a (hAX ha))
  have hcross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro a ha b hb
    rcases hstrong a (hAX ha) b (hBY hb) (hdis a ha b hb) with h | h | h | h
    · exact (hnot h).elim
    · exact (hBex b hb h).elim
    · exact (hAex a ha h).elim
    · exact h
  have hAu : u ∉ A.toList := fun h ↦ hu (hxsub (hAX (Finset.mem_toList.mp h)))
  have hBu : u ∉ B.toList := fun h ↦ hu (hysub (hBY (Finset.mem_toList.mp h)))
  have hAv : v ∉ A.toList := fun h ↦ hv (hxsub (hAX (Finset.mem_toList.mp h)))
  have hBv : v ∉ B.toList := fun h ↦ hv (hysub (hBY (Finset.mem_toList.mp h)))
  have hLen : A.toList.length = B.toList.length := by simp [hAc, hBc]
  have hsize : 2 ≤ A.toList.length := by simp [hAc]; omega
  obtain ⟨p, hpc, hpL⟩ := cycle_of_two_star_cross G u v A.toList B.toList hLen hsize
    huv A.nodup_toList B.nodup_toList
    (fun a ha b hb ↦ hdis a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb))
    hAu hBu hAv hBv
    (fun a ha ↦ hX a (hAX (Finset.mem_toList.mp ha)))
    (fun b hb ↦ hY b (hBY (Finset.mem_toList.mp hb)))
    (fun a ha b hb ↦ hcross a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb))
  exfalso
  apply hno
  refine ⟨u, p, hpc, ?_⟩
  simp only [Finset.length_toList, hAc] at hpL
  omega

#print axioms common_neighbors_of_two_heavy

end StrongCliqueWeighted
