import GainHundredArithmetic
import GainHundredLightBudget
import GainHundredNonrichPair

namespace StrongCliqueWeighted
open scoped BigOperators
variable {W : Type*} [DecidableEq W]

/-- Saving from the small number of rich slots survives padding unmatched slots. -/
theorem gain_hundred_small_budget_pad (K q l t a : ℕ)
    (hl : 2 ≤ l) (ht : t ≤ l) (ha : a ≤ t) (hr : a ≤ l/3)
    (hq : 3*(K/100) ≤ q) :
    (2*t).choose 2 + a*(2*q+l-2) + (t-a)*(q/2+(q+l-2)) + l*(K/100)
      ≤ l*(2*(q+l)-1+(l-2)) := by
  let c := 2*q+l-2
  let b := q/2+(q+l-2)
  let d := q-q/2
  have hcd : b+d = c := by dsimp [b,c,d]; omega
  have hsave := gain_hundred_nonrich_saving K l q hq
  have hsave' : l*(K/100) ≤ (l-a)*d :=
    hsave.trans (Nat.mul_le_mul_right d (by omega))
  have hchoose := Nat.choose_le_choose 2 (Nat.mul_le_mul_left 2 ht)
  have hcost := Nat.mul_le_mul_right b (show t-a ≤ l-a by omega)
  have hprod : a*c+(l-a)*b+(l-a)*d = l*c := by
    rw [Nat.add_assoc,← Nat.mul_add,hcd,← Nat.add_mul,show a+(l-a)=l by omega]
  have hcore : (2*l).choose 2 + l*c = l*(2*(q+l)-1+(l-2)) := by
    have hh := int_two_choose_two (2*l)
    have h₁ : ((2*(q+l)-1 : ℕ) : ℤ) = 2*((q : ℤ)+(l : ℤ))-1 := by
      push_cast [Nat.cast_sub (show 1 ≤ 2*(q+l) by omega)]
      ring
    have h₂ : ((l-2 : ℕ) : ℤ) = (l : ℤ)-2 := Nat.cast_sub (by omega)
    have hc : (c : ℤ) = 2*(q : ℤ)+(l : ℤ)-2 := by
      dsimp [c]
      push_cast [Nat.cast_sub (show 2 ≤ 2*q+l by omega)]
      ring
    push_cast at hh
    have h : ((2*l).choose 2 : ℤ)+(l : ℤ)*(c : ℤ) =
        (l : ℤ)*(((2*(q+l)-1 : ℕ) : ℤ)+((l-2 : ℕ) : ℤ)) := by
      rw [hc,h₁,h₂]
      nlinarith only [hh]
    exact_mod_cast h
  change (2*t).choose 2 + a*c+(t-a)*b + _ ≤ _
  omega

/-- The aggregate selected-edge bound from a cap on rich light pairs. -/
theorem light_pair_gain_hundred_small [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching J M) (O : MatchingOrientation M)
    (A : Finset {e // e ∈ M}) (K n : ℕ) (hn : 4 ≤ n) (hMn : M.card ≤ n)
    (hl : 2 ≤ n-A.card) (hq : 3*(K/100) ≤ A.card)
    (P : W → Prop) [DecidablePred P]
    (hrich : (((Finset.univ : Finset {e // e ∈ M}) \ A).filter
      fun i ↦ P (O.root i) ∨ P (O.partner i)).card ≤ (n-A.card)/3)
    (hcontact : ∀ v, ¬P v → ((A.image O.partner).filter (J.Adj v)).card ≤ A.card/2)
    (hheavy : ∀ i ∈ A, 2 ≤ ((freeVertices M).filter (J.Adj (O.root i))).card)
    (hlight : ∀ i ∉ A, ((freeVertices M).filter (J.Adj (O.root i))).card ≤ n-2 ∧
      ((freeVertices M).filter (J.Adj (O.partner i))).card ≤ n-2) :
    let l := n-A.card
    J.edgeFinset.card + l*(K/100) ≤
      (hitEdges J.edgeFinset (A.image O.root)).card + l*(2*n-1+(l-2)) := by
  classical
  let Z := freeVertices M
  let U := A.image O.partner
  let B := (Finset.univ : Finset {e // e ∈ M}) \ A
  let Q := fun i : {e // e ∈ M} ↦ P (O.root i) ∨ P (O.partner i)
  let C := B.filter Q
  let q := A.card
  let l := n-q
  let t := B.card
  let a := C.card
  let c := 2*q+l-2
  let b := q/2+(q+l-2)
  let cost := fun i : {e // e ∈ M} ↦ if Q i then c else b
  have hZA : Z = (Finset.univ : Finset W) \ matchedVertices M O := freeVertices_eq_sdiff M O
  have hZ : ∀ z ∈ Z, FreeOf M z := fun z hz ↦ (mem_freeVertices M z).mp hz
  have hBC : B.card = M.card-A.card := by
    change (Finset.univ \ A).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    simp
  have hQM : q ≤ M.card := by
    simpa [q] using Finset.card_le_card (Finset.subset_univ A)
  have hnm : q+l = n := by dsimp [l]; omega
  have hLL : 2 ≤ l := hl
  have hc : 2*q+((n-2)-q) = c := by dsimp [c]; omega
  have hb : q/2+max (n-2) (q/2) = b := by
    dsimp [b]
    rw [max_eq_left (by omega : q/2 ≤ n-2),hnm]
  have hp (i : {e // e ∈ M}) (hi : i ∉ A) :
      (Z.filter (J.Adj (O.root i))).card + (Z.filter (J.Adj (O.partner i))).card +
        (U.filter (J.Adj (O.root i))).card + (U.filter (J.Adj (O.partner i))).card ≤ cost i := by
    by_cases h : Q i
    · have hh := combined_pair_incidence_bound J M hM O Z hZ A hheavy (n-2)
        (by omega) i hi (hlight i hi).1 (hlight i hi).2
      change _ + _ + _ + _ ≤ 2*q+((n-2)-q) at hh
      simpa only [cost,if_pos h,hc] using hh
    · have hnC : ∀ v, v = O.root i ∨ v = O.partner i →
          (U.filter (J.Adj v)).card ≤ q/2 := by
        rintro v (rfl | rfl)
        · exact hcontact _ (fun h₁ ↦ h (Or.inl h₁))
        · exact hcontact _ (fun h₁ ↦ h (Or.inr h₁))
      have hh := nonrich_pair_cost J M hM O Z hZ A hheavy (n-2)
        (by omega) i hi (hlight i hi).1 (hlight i hi).2 hnC
      change _ + _ + _ + _ ≤ q/2+max (n-2) (q/2) at hh
      simpa only [cost,if_neg h,hb] using hh
  have hbound := coupled_nonheavy_with_independent_mates J M hM O A cost ∅
    (by simp) O.root (by simp) (by simp) (by simp)
    (by simpa only [← hZA] using hheavy) (by simpa only [← hZA] using hp)
  have hsum : (∑ i ∈ B, cost i) = a*c+(t-a)*b := by
    change (∑ i ∈ B, if Q i then c else b) = _
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have h₀ : (B.filter fun i ↦ ¬ Q i).card = t-a := by
      have hh : (B.filter fun i ↦ ¬ Q i) = B \ C := by
        ext i
        by_cases hi : i ∈ B <;> simp [C,hi]
      rw [hh,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    rw [h₀]
    rfl
  have hT : t = M.card-q := hBC
  have hal : a ≤ t := Finset.card_le_card (Finset.filter_subset _ _)
  have hTL : t ≤ l := by omega
  have hR : a ≤ l/3 := hrich
  have hAr := gain_hundred_small_budget_pad K q l t a hLL hTL hal hR hq
  change (2*t).choose 2 + a*c + (t-a)*b + _ ≤ _ at hAr
  have hAr' : (2*t).choose 2 + a*c + (t-a)*b + l*(K/100) ≤ l*(2*n-1+(l-2)) := by
    simpa only [hnm] using hAr
  simp only [Finset.card_empty, Nat.choose_zero_succ, Nat.add_zero] at hbound
  change J.edgeFinset.card ≤ (hitEdges J.edgeFinset (A.image O.root)).card +
    (2*(M.card-q)).choose 2 + ∑ i ∈ B, cost i at hbound
  rw [← hT,hsum] at hbound
  change J.edgeFinset.card+l*(K/100) ≤
    (hitEdges J.edgeFinset (A.image O.root)).card+l*(2*n-1+(l-2))
  omega

#print axioms gain_hundred_small_budget_pad
#print axioms light_pair_gain_hundred_small
end StrongCliqueWeighted
