import SharpExtremalSeven
import LightPairOmittedSaving

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W]

theorem minus_one_single_total_deficit (n q c : ℕ) (hn : 5 ≤ n) (hq : q+1 = n)
    (hc : 2*q.choose 2 ≤ 2*c+q) :
    2*(2*n-3)+2*n.choose 2 ≤ 2*c+(7*(n-1)-2) := by
  have hn1 : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := Nat.cast_sub (by omega)
  have h2n : ((2*n-3 : ℕ) : ℤ) = 2*(n : ℤ)-3 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hqZ : (q : ℤ)+1 = (n : ℤ) := by exact_mod_cast hq
  have he : 2*(q.choose 2 : ℤ) ≤ 2*(c : ℤ)+(q : ℤ) := by exact_mod_cast hc
  have h₁ := int_two_choose_two n
  have h₂ := int_two_choose_two q
  rw [show (q : ℤ) = (n : ℤ)-1 by omega] at h₂ he
  have h : 2*((2*n-3 : ℕ) : ℤ)+2*(n.choose 2 : ℤ) ≤
      2*(c : ℤ)+(7*((n-1 : ℕ) : ℤ)-2) := by
    rw [h2n,hn1]
    nlinarith only [h₁,h₂,he,show (5 : ℤ) ≤ (n : ℤ) by omega]
  have hz : ((7*(n-1)-2 : ℕ) : ℤ) = 7*((n-1 : ℕ) : ℤ)-2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← hz] at h
  exact_mod_cast h

/-! The next-degree theorem reduces to the branch with exactly three missing heavy pairs. -/
theorem sharp_minus_one_from_three_deficit [Fintype W] (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 4 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hD : 7*(k-1)-1 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (hthree : ∀ (O : MatchingOrientation M) (A : Finset {e // e ∈ M}),
      A.card + 3 = 2*k-1 →
      (∀ i, i ∈ A ↔ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card) →
      (∀ i, 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card →
        2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card) →
      H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  have hk3 : 3 ≤ k := by omega
  let n := 2*k-1
  let Z := freeVertices M
  let P : W → Prop := fun x ↦ 2*k-2 ≤ (Z.filter (H.Adj x)).card
  obtain ⟨O,hO⟩ := MatchingOrientation.exists_prioritized M P
  let A : Finset {e // e ∈ M} := Finset.univ.filter (fun i ↦ P (O.root i))
  let I := A.image O.root
  let q := A.card
  have hIC : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hq : q ≤ M.card := by
    have h := Finset.card_le_card (Finset.subset_univ A)
    simpa [q] using h
  have hZ : ∀ z ∈ Z, FreeOf M z := fun z hz ↦ (mem_freeVertices M z).mp hz
  have hIZ : ∀ u ∈ I, u ∉ Z := by
    intro x hx hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hZ (O.root i) hz i.val i.property (O.root_mem i)
  have hIheavy : ∀ a ∈ I, 2*k-2 ≤ (Z.filter (H.Adj a)).card := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hi).2
  by_cases hqN : q = n
  · have hA : A = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ A)
      have hm' : M.card ≤ n := hcap
      rw [← hqN] at hm'
      simpa [q] using hm'
    have hroot : ∀ e ∈ M, ∃ a ∈ I, ∃ b, e = s(a,b) := by
      intro e he
      let i : {e // e ∈ M} := ⟨e,he⟩
      have hi : i ∈ A := by simp [hA]
      exact ⟨O.root i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,O.partner i,O.edge_eq i⟩
    exact sharp_from_all_matched_heavy G H hHG hstrong M hM I Z k Δ hk3
      (hIC.trans hqN) hIZ hZ hroot hIheavy hno (fun a _ ↦ hd a)
  · have hZA : Z = (Finset.univ : Finset W) \ matchedVertices M O := freeVertices_eq_sdiff M O
    have hheavy : ∀ i ∈ A, 2 ≤ (Z.filter (H.Adj (O.root i))).card := by
      intro i hi
      have h : 2*k-2 ≤ (Z.filter (H.Adj (O.root i))).card := (Finset.mem_filter.mp hi).2
      omega
    have hlight : ∀ i ∉ A, (Z.filter (H.Adj (O.root i))).card ≤ n-2 ∧
        (Z.filter (H.Adj (O.partner i))).card ≤ n-2 := by
      intro i hi
      have hn : ¬ P (O.root i) := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hp : ¬ P (O.partner i) := fun h ↦ hn (hO i h)
      dsimp [P] at hn hp
      dsimp [n]
      omega
    have hbc : 2 ≤ n-2 := by dsimp [n]; omega
    have hB := coupled_nonheavy_edge_budget H M hM O (n-2) hbc A
      (by simpa only [← hZA] using hheavy) (by simpa only [← hZA] using hlight)
    have hsub : H.edgeFinset ⊆ G.edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | h a b =>
        intro he
        exact SimpleGraph.mem_edgeFinset.mpr (hHG (SimpleGraph.mem_edgeFinset.mp he))
    have hInc := selected_incidence_bound G H.edgeFinset I hsub Δ (fun a _ ↦ hd a)
    have hql : q < n := lt_of_le_of_ne (hq.trans hcap) hqN
    have hns : 5 ≤ n := by dsimp [n]; omega
    let e := (insideEdges G.edgeFinset I).card
    let l := n-q
    by_cases h3 : l = 3
    · apply hthree O A (by change q+3 = n; dsimp [l] at h3; omega)
      · intro i; simp [A,P,Z]
      · exact hO
    have hspec : l*(7*(n-1)-2) = l*(7*(n-1))-2*l := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm l 2]
    have hdef : ∃ b : ℕ, H.edgeFinset.card ≤ (hitEdges H.edgeFinset I).card + b ∧
        2*b+2*n.choose 2 ≤ 2*e+l*(7*(n-1)-2) := by
      by_cases hsmall : l ≤ 2
      · have hpos : 1 ≤ l := by dsimp [l]; omega
        have hqs : 2*k-4 < q := by dsimp [l,n] at *; omega
        have hpair : ∀ i ∉ A,
            (Z.filter (H.Adj (O.root i))).card + (Z.filter (H.Adj (O.partner i))).card +
              ((A.image O.partner).filter (H.Adj (O.root i))).card +
              ((A.image O.partner).filter (H.Adj (O.partner i))).card ≤ q-1+(n-2) := by
          intro i hi
          have hmiss : ∀ v, v = O.root i ∨ v = O.partner i →
              ((A.image O.partner).filter (H.Adj v)).card < A.card := by
            intro v hv
            apply light_port_misses_heavy_mate G H hHG hstrong M hM O A Z hZ k hk3
              hqs
              (fun j hj ↦ hIheavy _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)) hno v
            · intro hvI
              obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hvI
              rcases hv with rfl | rfl
              · exact hi ((O.root_injective hM.1 he) ▸ hj)
              · exact O.root_ne_any_partner hM.1 j i he
            · intro hvJ
              obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hvJ
              rcases hv with rfl | rfl
              · exact O.root_ne_any_partner hM.1 i j he.symm
              · exact hi ((O.partner_injective hM.1 he) ▸ hj)
            · intro hz
              rcases hv with rfl | rfl
              · exact hZ _ hz i.val i.property (O.root_mem i)
              · exact hZ _ hz i.val i.property (O.partner_mem i)
          have hc := short_deficit_pair_cost H M hM O Z hZ A hheavy (n-2) hbc i hi
            (hlight i hi).1 (hlight i hi).2 hmiss
          have hmax : max (n-2) (A.card-1) = n-2 := by
            change max (n-2) (q-1) = _
            exact max_eq_left (by dsimp [l] at hpos; omega)
          rw [hmax] at hc
          change _ + _ + _ + _ ≤ q-1+(n-2) at hc
          omega
        have hcost := coupled_nonheavy_with_cost H M hM O A (q-1+(n-2))
          (by simpa only [← hZA] using hheavy) (by simpa only [← hZA] using hpair)
        change H.edgeFinset.card ≤ (hitEdges H.edgeFinset I).card +
          (2*(M.card-q)).choose 2+(M.card-q)*(q-1+(n-2)) at hcost
        by_cases hs : l = 1
        · have hqn : q+1 = n := by dsimp [l] at hs; omega
          have hmono := Nat.choose_le_choose 2 (show 2*(M.card-q) ≤ 2 by omega)
          have hm' := Nat.mul_le_mul_right (q-1+(n-2)) (show M.card-q ≤ 1 by omega)
          norm_num at hmono
          simp only [one_mul] at hm'
          have h := heavy_core_single_deficit_density G H hHG hstrong I Z k hk3
            (by rw [hIC]; exact hqn) hIZ hIheavy hno
          rw [hIC] at h
          refine ⟨2*n-3, by omega, ?_⟩
          simpa [hs] using minus_one_single_total_deficit n q e hns hqn h
        · have h2 : l = 2 := by omega
          have h2q : q+2 = n := by dsimp [l] at h2; omega
          have hmono := Nat.choose_le_choose 2 (show 2*(M.card-q) ≤ 4 by omega)
          have hm' := Nat.mul_le_mul_right (q-1+(n-2)) (show M.card-q ≤ 2 by omega)
          rw [show (4 : ℕ).choose 2 = 6 by decide] at hmono
          have hQ : k < q := by dsimp [n] at h2q; omega
          have hbound := heavy_core_half_complement_bound G H hHG hstrong I Z k hk3
            (by omega) (by omega) hIZ hIheavy hno
          rw [hIC] at hbound
          change 2*q.choose 2 ≤ 2*e+q*(n-q) at hbound
          have hDens := seven_large_total_deficit n q e hns (by omega) (by omega)
            (seven_large_deficit_arithmetic n q e (by omega) hbound)
          rw [← show l = n-q by rfl,h2] at hDens
          rw [h2] at hspec
          refine ⟨4*n-4, by omega, ?_⟩
          rw [h2]
          omega
      · have h4 : 4 ≤ l := by omega
        have hn7 : 7 ≤ n := by dsimp [n]; omega
        have hbudget := light_pair_omitted_saving H M hM O A n hn7 hcap
          (by change 3 ≤ l; omega) hheavy hlight
        change H.edgeFinset.card + (if l = 3 then 2 else l) ≤
          (hitEdges H.edgeFinset I).card + l*(2*n-1+(l-2)) at hbudget
        rw [if_neg h3] at hbudget
        have hh := Nat.le_mul_of_pos_right l (show 0 < 2*n-1+(l-2) by omega)
        refine ⟨l*(2*n-1+(l-2))-l, by omega, ?_⟩
        have hdens : 2*(l*(2*n-1+(l-2)))+2*n.choose 2 ≤ 2*e+l*(7*(n-1)) := by
          by_cases hQ : k < q
          · have hbound := heavy_core_half_complement_bound G H hHG hstrong I Z k hk3
              (by omega) (by omega) hIZ hIheavy hno
            rw [hIC] at hbound
            change 2*q.choose 2 ≤ 2*e+q*(n-q) at hbound
            exact seven_large_total_deficit n q e hns (by omega) (by omega)
              (seven_large_deficit_arithmetic n q e (by omega) hbound)
          · have hwin : n-1 ≤ 2*l := by dsimp [l,n] at *; omega
            have hln : l ≤ n := by dsimp [l]; omega
            have hsmall := seven_small_total_deficit n l hns (by omega) hln hwin
            omega
        omega
    obtain ⟨b,hb,hbdef⟩ := hdef
    have hD' : 7*(n-1)-2 ≤ 2*Δ := by dsimp [n]; omega
    have hdeg := Nat.mul_le_mul_left l hD'
    rw [Nat.mul_left_comm l 2 Δ] at hdeg
    have hs : q+l = n := by dsimp [l]; omega
    have hsplit : q*Δ+l*Δ = n*Δ := by rw [← Nat.add_mul,hs]
    rw [hIC] at hInc
    change (hitEdges H.edgeFinset I).card + e ≤ q*Δ at hInc
    change H.edgeFinset.card + n.choose 2 ≤ n*Δ
    omega

#print axioms sharp_minus_one_from_three_deficit
end StrongCliqueWeighted
