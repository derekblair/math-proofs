import Mathlib
open scoped BigOperators
namespace PredecessorBudget
theorem local_bound (r n t : ℕ) (hn : 1 ≤ n) (h : r*t ≤ (r-1)*n)
    (hr : 1 ≤ r) : t+1 ≤ n := by
  by_contra! hbad
  have h1 : n ≤ t := by omega
  have h2 := Nat.mul_le_mul_left r h1
  have h3 : (r-1)*n + n = r*n := by
    have hh : r-1+1=r := by omega
    calc
      (r-1)*n + n = (r-1+1)*n := by ring
      _ = r*n := by rw [hh]
  omega
theorem total_bound {I : Type} [DecidableEq I] (O : Finset I) (r : ℕ)
    (n t : I → ℕ) (hr : 1 ≤ r)
    (hn : ∀ i ∈ O, 1 ≤ n i)
    (h : ∀ i ∈ O, r*t i ≤ (r-1)*n i) :
    O.card + (∑ i ∈ O, t i) ≤ ∑ i ∈ O, n i := by
  have hs : (∑ i ∈ O, (t i + 1)) ≤ ∑ i ∈ O, n i :=
    Finset.sum_le_sum (fun i hi => local_bound r (n i) (t i) (hn i hi) (h i hi) hr)
  rw [Finset.sum_add_distrib] at hs
  simp at hs
  omega
#print axioms total_bound
theorem cover_lower_bound {I V : Type} [Fintype I] [DecidableEq I]
    [DecidableEq V] (r : ℕ) (hr : 0 < r) (S : Finset V) (owner : V → I)
    (pred : I → I) (extra : V → Finset (I × Fin r))
    (hbudget : ∀ v ∈ S, (extra v).card ≤ r-1)
    (hpred : ∀ v ∈ S, ∀ l ∈ extra v, l.1 ≠ owner v → pred l.1 = owner v)
    (hcover : ∀ l : I × Fin r, ∃ v ∈ S, owner v = l.1 ∨ l ∈ extra v) :
    Fintype.card I ≤ S.card := by
  classical
  let O := S.image owner
  let M := Finset.univ \ O
  let n := fun i => (S.filter (fun v => owner v = i)).card
  let t := fun i => (M.filter (fun j => pred j = i)).card
  have hM : ∀ j ∈ M, pred j ∈ O := by
    intro j hj
    obtain ⟨v,hv,h⟩ := hcover (j,⟨0,hr⟩)
    have hnot : j ∉ O := (Finset.mem_sdiff.mp hj).2
    have hne : owner v ≠ j := fun he => hnot (Finset.mem_image.mpr ⟨v,hv,he⟩)
    have hp := hpred v hv (j,⟨0,hr⟩) (h.resolve_left hne) (Ne.symm hne)
    exact Finset.mem_image.mpr ⟨v,hv,hp.symm⟩
  have hn : ∀ i ∈ O, 1 ≤ n i := by
    intro i hi
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hi
    exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,he⟩⟩
  have hcounts : ∀ i ∈ O, r*t i ≤ (r-1)*n i := by
    intro i hi
    let T := M.filter (fun j => pred j = i)
    let A := S.filter (fun v => owner v = i)
    have hsub : T ×ˢ (Finset.univ : Finset (Fin r)) ⊆ A.biUnion extra := by
      intro l hl
      obtain ⟨hj,_⟩ := Finset.mem_product.mp hl
      obtain ⟨hjM,hji⟩ := Finset.mem_filter.mp hj
      obtain ⟨v,hv,h⟩ := hcover l
      have hnot : l.1 ∉ O := (Finset.mem_sdiff.mp hjM).2
      have hne : owner v ≠ l.1 := fun he => hnot (Finset.mem_image.mpr ⟨v,hv,he⟩)
      have he := h.resolve_left hne
      have hp := hpred v hv l he (Ne.symm hne)
      exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hp.symm.trans hji⟩,he⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_biUnion_le (s := A) (t := extra)
    have h3 : (∑ v ∈ A, (extra v).card) ≤ ∑ _v ∈ A, (r-1) :=
      Finset.sum_le_sum (fun v hv => hbudget v (Finset.mem_filter.mp hv).1)
    simp at h3
    change r*T.card ≤ (r-1)*A.card
    calc
      r*T.card = T.card*r := Nat.mul_comm _ _
      _ ≤ (A.biUnion extra).card := h1
      _ ≤ ∑ v ∈ A, (extra v).card := h2
      _ ≤ A.card*(r-1) := h3
      _ = (r-1)*A.card := Nat.mul_comm _ _
  have hnSum : (∑ i ∈ O, n i) = S.card := by
    rw [show (∑ i ∈ O, n i) = (∑ i ∈ O, (S.filter (fun v => owner v = i)).card) by rfl,
        Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    exact Finset.filter_eq_self.mpr (fun v hv => Finset.mem_image_of_mem owner hv)
  have htSum : (∑ i ∈ O, t i) = M.card := by
    rw [show (∑ i ∈ O, t i) = (∑ i ∈ O, (M.filter (fun j => pred j = i)).card) by rfl,
        Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    exact Finset.filter_eq_self.mpr hM
  have htotal := total_bound O r n t hr hn hcounts
  rw [hnSum,htSum] at htotal
  have hcard : M.card = Fintype.card I - O.card := by
    simp [M, Finset.card_sdiff]
  rw [hcard] at htotal
  have hO := Finset.card_le_univ O
  omega

#print axioms cover_lower_bound
end PredecessorBudget
