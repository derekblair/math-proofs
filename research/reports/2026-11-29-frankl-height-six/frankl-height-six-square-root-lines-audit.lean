import Mathlib

namespace FranklCoverTrace

/-- An intersection encodes the part of the first member not already fixed by
the cover. This is a purely finite set identity. -/
theorem recoverLeft {α : Type*} [DecidableEq α]
    {P Q U X Y : Finset α} (hc : P ∪ Q = U)
    (hPX : P ⊆ X) (hQY : Q ⊆ Y) (hX : X ⊆ U) :
    X = P ∪ ((X ∩ Y) ∩ Q) := by
  ext a
  constructor
  · intro ha
    have h : a ∈ P ∪ Q := by rw [hc]; exact hX ha
    rcases Finset.mem_union.mp h with hp | hq
    · exact Finset.mem_union.mpr (Or.inl hp)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨ha, hQY hq⟩, hq⟩))
  · intro ha
    rcases Finset.mem_union.mp ha with hp | hq
    · exact hPX hp
    · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hq).1).1

theorem card_cover_product_le {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) {P Q U : Finset α}
    (hc : P ∪ Q = U) (hsub : ∀ X ∈ G, X ⊆ U)
    (hi : ∀ X ∈ G, ∀ Y ∈ G, X ∩ Y ∈ G) :
    (G.filter fun X => P ⊆ X).card * (G.filter fun Y => Q ⊆ Y).card ≤ G.card := by
  let A := G.filter fun X => P ⊆ X
  let B := G.filter fun Y => Q ⊆ Y
  change A.card * B.card ≤ G.card
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun z : Finset α × Finset α => z.1 ∩ z.2) ?_ ?_
  · intro z hz
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (show z ∈ A ×ˢ B from hz)
    exact hi z.1 (Finset.mem_filter.mp h1).1 z.2 (Finset.mem_filter.mp h2).1
  · intro z hz w hw he
    obtain ⟨z1,z2⟩ := Finset.mem_product.mp (show z ∈ A ×ˢ B from hz)
    obtain ⟨w1,w2⟩ := Finset.mem_product.mp (show w ∈ A ×ˢ B from hw)
    obtain ⟨zg1,zp⟩ := Finset.mem_filter.mp z1
    obtain ⟨zg2,zq⟩ := Finset.mem_filter.mp z2
    obtain ⟨wg1,wp⟩ := Finset.mem_filter.mp w1
    obtain ⟨wg2,wq⟩ := Finset.mem_filter.mp w2
    change z.1 ∩ z.2 = w.1 ∩ w.2 at he
    have hc' : Q ∪ P = U := by simpa [Finset.union_comm] using hc
    apply Prod.ext
    · calc
        z.1 = P ∪ ((z.1 ∩ z.2) ∩ Q) := recoverLeft hc zp zq (hsub _ zg1)
        _ = P ∪ ((w.1 ∩ w.2) ∩ Q) := by rw [he]
        _ = w.1 := (recoverLeft hc wp wq (hsub _ wg1)).symm
    · calc
        z.2 = Q ∪ ((z.1 ∩ z.2) ∩ P) := by
          rw [Finset.inter_comm z.1 z.2]
          exact recoverLeft hc' zq zp (hsub _ zg2)
        _ = Q ∪ ((w.1 ∩ w.2) ∩ P) := by rw [he]
        _ = w.2 := by
          rw [Finset.inter_comm w.1 w.2]
          exact (recoverLeft hc' wq wp (hsub _ wg2)).symm

theorem card_cover_trace_le_neither {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) {P Q U : Finset α}
    (hc : P ∪ Q = U) (hsub : ∀ X ∈ G, X ⊆ U)
    (hQ : Q ∈ G) (hnot : ¬ P ⊆ Q) (hU : U ∉ G)
    (hi : ∀ X ∈ G, ∀ Y ∈ G, X ∩ Y ∈ G) :
    (G.filter fun X => P ⊆ X).card ≤
      (G.filter fun X => ¬ P ⊆ X ∧ ¬ Q ⊆ X).card := by
  let A := G.filter fun X => P ⊆ X
  let R := G.filter fun X => ¬ P ⊆ X ∧ ¬ Q ⊆ X
  change A.card ≤ R.card
  refine Finset.card_le_card_of_injOn (fun X => X ∩ Q) ?_ ?_
  · intro X hx
    obtain ⟨hX,hPX⟩ := Finset.mem_filter.mp (show X ∈ A from hx)
    apply Finset.mem_filter.mpr
    refine ⟨hi X hX Q hQ, ?_, ?_⟩
    · intro h
      exact hnot (h.trans Finset.inter_subset_right)
    · intro h
      have hQX : Q ⊆ X := h.trans Finset.inter_subset_left
      have hUX : U ⊆ X := by
        rw [← hc]
        intro a ha
        exact (Finset.mem_union.mp ha).elim (fun z => hPX z) (fun z => hQX z)
      have he := hUX.antisymm (hsub _ hX)
      exact hU (he.symm ▸ hX)
  · intro X hx Y hy he
    obtain ⟨hX,hPX⟩ := Finset.mem_filter.mp (show X ∈ A from hx)
    obtain ⟨hY,hPY⟩ := Finset.mem_filter.mp (show Y ∈ A from hy)
    have recon (Z : Finset α) (hz : Z ∈ G) (hp : P ⊆ Z) : Z = P ∪ (Z ∩ Q) := by
      simpa [Finset.inter_assoc] using recoverLeft (Y := Q) hc hp (le_refl Q) (hsub _ hz)
    exact (recon X hX hPX).trans ((congrArg (fun W : Finset α => P ∪ W) he).trans (recon Y hY hPY).symm)

#print axioms card_cover_product_le
#print axioms card_cover_trace_le_neither

end FranklCoverTrace
