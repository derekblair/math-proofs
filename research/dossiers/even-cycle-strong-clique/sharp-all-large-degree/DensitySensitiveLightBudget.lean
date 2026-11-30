import GainHundredPacking
import LightPairOmittedSaving

namespace StrongCliqueWeighted
open scoped BigOperators
variable {W : Type*} [DecidableEq W]

/-- Preserve the full binomial saving, without converting it to a fixed linear gain. -/
theorem density_sensitive_light_budget_pad (q l t a : ℕ) (ht : t ≤ l) (hat : a ≤ t)
    (hl : 4 ≤ l) :
    (2*t).choose 2 + a*(2*q+l-2) + (t-a)*(q+max 2 q) +
      l.choose 2 ≤ l*(2*(q+l)-1+(l-2)) + a.choose 2 + (if 2 ≤ q then 1 else 6) := by
  let c := 2*q+l-2
  let b := q+max 2 q
  let d := c-b
  have hbc : b ≤ c := by
    dsimp [b,c]
    by_cases h : 2 ≤ q
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega : q ≤ 2)]; omega
  have hd : l-4 ≤ d := by
    dsimp [d,b,c]
    by_cases h : 2 ≤ q
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega : q ≤ 2)]; omega
  have hd' : 2 ≤ q → l-2 ≤ d := by
    intro h
    dsimp [d,b,c]
    rw [max_eq_right h]
    omega
  have ha := hat.trans ht
  have hs : l.choose 2 ≤ (l-a)*d+a.choose 2+(if 2 ≤ q then 1 else 6) := by
    obtain ⟨h1,h2⟩ := gain_hundred_packing_minima l a d ha hl
    by_cases h : 2 ≤ q
    · simpa [h] using h1 (hd' h)
    · simpa [h] using h2 hd
  have hchoose := Nat.choose_le_choose 2 (Nat.mul_le_mul_left 2 ht)
  have hcost := Nat.mul_le_mul_right b (show t-a ≤ l-a by omega)
  have hprod : a*c+(l-a)*b+(l-a)*d = l*c := by
    rw [Nat.add_assoc,← Nat.mul_add,show b+d=c by dsimp [d]; omega,
      ← Nat.add_mul,show a+(l-a)=l by omega]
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
  change (2*t).choose 2 + a*c + (t-a)*b + _ ≤ _
  omega

/-- Recover the full binomial saving over all padded deficit slots. This counts actual, distinct forbidden
internal edges and allows the maximum matching to leave slots unused. -/
theorem density_sensitive_light_budget [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (O : MatchingOrientation M)
    (A : Finset {e // e ∈ M}) (n : ℕ) (hn : 7 ≤ n) (hMn : M.card ≤ n)
    (hl : 4 ≤ n-A.card)
    (hheavy : ∀ i ∈ A,
      2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hlight : ∀ i ∉ A, ((freeVertices M).filter (H.Adj (O.root i))).card ≤ n-2 ∧
      ((freeVertices M).filter (H.Adj (O.partner i))).card ≤ n-2) :
    let l := n-A.card
    H.edgeFinset.card + l.choose 2 ≤
      (hitEdges H.edgeFinset (A.image O.root)).card + l*(2*n-1+(l-2)) + (if 2 ≤ A.card then 1 else 6) := by
  classical
  let Z := freeVertices M
  let J := A.image O.partner
  let B := (Finset.univ : Finset {e // e ∈ M}) \ A
  let P := fun i : {e // e ∈ M} ↦
    2 ≤ (Z.filter (H.Adj (O.root i))).card ∨ 2 ≤ (Z.filter (H.Adj (O.partner i))).card
  let C := B.filter P
  let q := A.card
  let l := n-q
  let t := B.card
  let a := C.card
  let c := 2*q+l-2
  let b := q+max 2 q
  let cost := fun i : {e // e ∈ M} ↦ if P i then c else b
  have hZA : Z = (Finset.univ : Finset W) \ matchedVertices M O := freeVertices_eq_sdiff M O
  have hZ : ∀ z ∈ Z, FreeOf M z := fun z hz ↦ (mem_freeVertices M z).mp hz
  have hBC : B.card = M.card-A.card := by
    change (Finset.univ \ A).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    simp
  have hq : q ≤ M.card := by
    simpa [q] using Finset.card_le_card (Finset.subset_univ A)
  have hnm : q+l = n := by dsimp [l]; omega
  have hc : 2*q+((n-2)-q) = c := by dsimp [c,l]; omega
  have hp (i : {e // e ∈ M}) (hi : i ∉ A) :
      (Z.filter (H.Adj (O.root i))).card + (Z.filter (H.Adj (O.partner i))).card +
        (J.filter (H.Adj (O.root i))).card + (J.filter (H.Adj (O.partner i))).card ≤ cost i := by
    by_cases h : P i
    · have hbc : 2 ≤ n-2 := by omega
      have hh := combined_pair_incidence_bound H M hM O Z hZ A hheavy (n-2) hbc i hi
        (hlight i hi).1 (hlight i hi).2
      change _ + _ + _ + _ ≤ 2*q+((n-2)-q) at hh
      simpa only [cost,if_pos h,hc] using hh
    · have h₁ : (Z.filter (H.Adj (O.root i))).card < 2 := Nat.lt_of_not_ge (fun hx ↦ h (Or.inl hx))
      have h₂ : (Z.filter (H.Adj (O.partner i))).card < 2 := Nat.lt_of_not_ge (fun hx ↦ h (Or.inr hx))
      have hh := nonlarge_pair_cost H M hM O Z hZ A hheavy i hi h₁ h₂
      change _ + _ + _ + _ ≤ b at hh
      simpa only [cost,if_neg h] using hh
  have hbound := coupled_nonheavy_with_independent_mates H M hM O A cost C
    (fun i hi ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2)
    (largeLightBack H O Z)
    (by intro i hi; unfold largeLightBack; split <;> simp)
    (fun i _ j _ h ↦ largeLightBack_inj H hM O Z h)
    (fun i hi j hj ↦ largeLightBack_independent H M hM O Z hZ i j
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    (by simpa only [← hZA] using hheavy)
    (by simpa only [← hZA] using hp)
  have hsum : (∑ i ∈ B, cost i) = a*c+(t-a)*b := by
    change (∑ i ∈ B, if P i then c else b) = _
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have h₀ : (B.filter fun i ↦ ¬ P i).card = t-a := by
      have hs : (B.filter fun i ↦ ¬ P i) = SDiff.sdiff B C := by
        ext i
        by_cases hi : i ∈ B <;> simp [C,hi]
      rw [hs,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    rw [h₀]
    change a*c+(t-a)*b = a*c+(t-a)*b
    rfl
  change H.edgeFinset.card + a.choose 2 ≤ (hitEdges H.edgeFinset (A.image O.root)).card +
    (2*(M.card-q)).choose 2 + ∑ i ∈ B, cost i at hbound
  have hT : t = M.card-q := hBC
  have hal : a ≤ t := Finset.card_le_card (Finset.filter_subset _ _)
  have hTL : t ≤ l := by dsimp [l]; omega
  rw [← hT,hsum] at hbound
  have hA := density_sensitive_light_budget_pad q l t a hTL hal hl
  rw [hnm] at hA
  change (2*t).choose 2 + a*c + (t-a)*b + _ ≤ _ at hA
  change H.edgeFinset.card + l.choose 2 ≤
    (hitEdges H.edgeFinset (A.image O.root)).card + l*(2*n-1+(l-2)) + (if 2 ≤ q then 1 else 6)
  omega

#print axioms density_sensitive_light_budget_pad
#print axioms density_sensitive_light_budget
end StrongCliqueWeighted
