import SharpExtremalLarge
import HeavyPartnerSaving
import FlexibleEdgeBudget

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W]

theorem seven_large_deficit_arithmetic (n q e : ℕ) (hq : q ≤ n)
    (he : 2*q.choose 2 ≤ 2*e + q*(n-q)) :
    2*n.choose 2 ≤ 2*e+(n-q)*(n+2*q-1) := by
  by_cases hn : n = 0
  · simp [hn]
  have h₁ := int_two_choose_two n
  have h₂ := int_two_choose_two q
  have hl : ((n-q : ℕ) : ℤ) = (n : ℤ)-(q : ℤ) := Nat.cast_sub hq
  have hR : ((n+2*q-1 : ℕ) : ℤ) = (n : ℤ)+2*(q : ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have he' : 2*(q.choose 2 : ℤ) ≤ 2*(e : ℤ)+(q : ℤ)*(((n-q : ℕ) : ℤ)) := by
    exact_mod_cast he
  rw [hl] at he'
  have hf : 2*(n.choose 2 : ℤ) ≤ 2*(e : ℤ)+
      ((n-q : ℕ) : ℤ) * ((n+2*q-1 : ℕ) : ℤ) := by
    rw [hl,hR]
    nlinarith only [h₁,h₂,he']
  exact_mod_cast hf

theorem seven_small_total_deficit (n l : ℕ) (hn : 5 ≤ n) (hl : 2 ≤ l)
    (hln : l ≤ n) (hwin : n-1 ≤ 2*l) :
    2*(l*(2*n-1+(l-2)))+2*n.choose 2 ≤ l*(7*(n-1)) := by
  have h := int_two_choose_two n
  have hn1 : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := Nat.cast_sub (by omega)
  have h2n : ((2*n-1 : ℕ) : ℤ) = 2*(n : ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hl2 : ((l-2 : ℕ) : ℤ) = (l : ℤ)-2 := Nat.cast_sub hl
  have hp : 0 ≤ ((n : ℤ)-(l : ℤ))*(2*(l : ℤ)-(n : ℤ)+1) :=
    mul_nonneg (by omega) (by omega)
  have hs : 0 ≤ (l : ℤ)*((n : ℤ)-1) := mul_nonneg (by omega) (by omega)
  have ht : 2*((l : ℤ)*(((2*n-1 : ℕ) : ℤ)+((l-2 : ℕ) : ℤ))) +
      2*(n.choose 2 : ℤ) ≤ (l : ℤ)*(7*((n-1 : ℕ) : ℤ)) := by
    rw [h2n,hl2,hn1]
    nlinarith only [h,hp,hs]
  exact_mod_cast ht

theorem seven_large_total_deficit (n q c : ℕ) (hn : 5 ≤ n) (hq : q ≤ n)
    (hl : 2 ≤ n-q) (hc : 2*n.choose 2 ≤ 2*c+(n-q)*(n+2*q-1)) :
    2*((n-q)*(2*n-1+(n-q-2)))+2*n.choose 2 ≤
      2*c+(n-q)*(7*(n-1)) := by
  have hn1 : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := Nat.cast_sub (by omega)
  have h2n : ((2*n-1 : ℕ) : ℤ) = 2*(n : ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h2 : ((n-q-2 : ℕ) : ℤ) = ((n-q : ℕ) : ℤ)-2 := Nat.cast_sub hl
  have h3 : ((n+2*q-1 : ℕ) : ℤ) = (n : ℤ)+2*(q : ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsub : ((n-q : ℕ) : ℤ) = (n : ℤ)-(q : ℤ) := Nat.cast_sub hq
  have he : 2*(n.choose 2 : ℤ) ≤ 2*(c : ℤ)+((n-q : ℕ) : ℤ)*((n+2*q-1 : ℕ) : ℤ) := by
    exact_mod_cast hc
  have hp : 0 ≤ ((n-q : ℕ) : ℤ)*(((n-q : ℕ) : ℤ)-1) :=
    mul_nonneg (by omega) (by omega)
  rw [hsub] at hp
  rw [h3,hsub] at he
  have ht : 2*(((n-q : ℕ) : ℤ)*(((2*n-1 : ℕ) : ℤ)+((n-q-2 : ℕ) : ℤ))) +
      2*(n.choose 2 : ℤ) ≤ 2*(c : ℤ)+((n-q : ℕ) : ℤ)*(7*((n-1 : ℕ) : ℤ)) := by
    rw [h2, h2n, hn1, hsub]
    nlinarith only [he,hp]
  exact_mod_cast ht

theorem seven_single_total_deficit (n q c : ℕ) (hn : 5 ≤ n) (hq : q+1 = n)
    (hc : 2*q.choose 2 ≤ 2*c+q) :
    2*(2*n-3)+2*n.choose 2 ≤ 2*c+7*(n-1) := by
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
      2*(c : ℤ)+7*((n-1 : ℕ) : ℤ) := by
    rw [h2n,hn1]
    nlinarith only [h₁,h₂,he,show (5 : ℤ) ≤ (n : ℤ) by omega]
  exact_mod_cast h

theorem sharp_seven_of_matching_cap [Fintype W] (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 3 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hD : 7*(k-1) ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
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
    exact sharp_from_all_matched_heavy G H hHG hstrong M hM I Z k Δ hk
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
    have hdef : ∃ b : ℕ, H.edgeFinset.card ≤ (hitEdges H.edgeFinset I).card + b ∧
        2*b+2*n.choose 2 ≤ 2*e+l*(7*(n-1)) := by
      by_cases hs : l = 1
      · have hqn : q+1 = n := by dsimp [l] at hs; omega
        have hpair : ∀ i ∉ A,
            (Z.filter (H.Adj (O.root i))).card + (Z.filter (H.Adj (O.partner i))).card +
              ((A.image O.partner).filter (H.Adj (O.root i))).card +
              ((A.image O.partner).filter (H.Adj (O.partner i))).card ≤ 2*q-2 := by
          intro i hi
          have hmiss : ∀ v, v = O.root i ∨ v = O.partner i →
              ((A.image O.partner).filter (H.Adj v)).card < A.card := by
            intro v hv
            apply light_port_misses_heavy_mate G H hHG hstrong M hM O A Z hZ k hk
              (by change 2*k-4 < q; dsimp [n] at hqn; omega)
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
          have hmax : max (n-2) (A.card-1) = q-1 := by
            change max (n-2) (q-1) = _
            rw [show n-2 = q-1 by omega, max_self]
          rw [hmax] at hc
          change _ + _ + _ + _ ≤ (q-1)+(q-1) at hc
          omega
        have hcost := coupled_nonheavy_with_cost H M hM O A (2*q-2)
          (by simpa only [← hZA] using hheavy) (by simpa only [← hZA] using hpair)
        change H.edgeFinset.card ≤ (hitEdges H.edgeFinset I).card +
          (2*(M.card-q)).choose 2+(M.card-q)*(2*q-2) at hcost
        have hmono := Nat.choose_le_choose 2 (show 2*(M.card-q) ≤ 2 by omega)
        have hm' := Nat.mul_le_mul_right (2*q-2) (show M.card-q ≤ 1 by omega)
        norm_num at hmono
        simp only [one_mul] at hm'
        have h := heavy_core_single_deficit_density G H hHG hstrong I Z k hk
          (by rw [hIC]; exact hqn) hIZ hIheavy hno
        rw [hIC] at h
        refine ⟨2*n-3, by omega, ?_⟩
        simpa [hs] using seven_single_total_deficit n q e hns hqn h
      · have hl : 2 ≤ l := by dsimp [l] at *; omega
        have hbudget := coupled_omitted_count n q M.card hns hq hcap hql
        change H.edgeFinset.card ≤ (hitEdges H.edgeFinset I).card +
          (2*(M.card-q)).choose 2+(M.card-q)*(2*q+((n-2)-q)) at hB
        refine ⟨l*(2*n-1+(l-2)), by dsimp [l]; omega, ?_⟩
        by_cases hQ : k < q
        · have hbound := heavy_core_half_complement_bound G H hHG hstrong I Z k hk
            (by omega) (by omega) hIZ hIheavy hno
          rw [hIC] at hbound
          change 2*q.choose 2 ≤ 2*e+q*(n-q) at hbound
          exact seven_large_total_deficit n q e hns (by omega) hl
            (seven_large_deficit_arithmetic n q e (by omega) hbound)
        · have hwin : n-1 ≤ 2*l := by dsimp [l,n] at *; omega
          have hln : l ≤ n := by dsimp [l]; omega
          have hsmall := seven_small_total_deficit n l hns hl hln hwin
          omega
    obtain ⟨b,hb,hbdef⟩ := hdef
    have hD' : 7*(n-1) ≤ 2*Δ := by dsimp [n]; omega
    have hdeg := Nat.mul_le_mul_left l hD'
    rw [Nat.mul_left_comm l 2 Δ] at hdeg
    have hs : q+l = n := by dsimp [l]; omega
    have hsplit : q*Δ+l*Δ = n*Δ := by rw [← Nat.add_mul,hs]
    rw [hIC] at hInc
    change (hitEdges H.edgeFinset I).card + e ≤ q*Δ at hInc
    change H.edgeFinset.card + n.choose 2 ≤ n*Δ
    omega

/-- Upper half of the sharp finite strong-clique theorem, with no
explicit maximum matching parameter or matching-size bound. -/
theorem strong_clique_upper_seven [Fintype W] (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (k Δ : ℕ) (hk : 4 ≤ k) (hD : 7*(k-1) ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  obtain ⟨M,hM⟩ := exists_max_edge_matching H
  have hcap := PairPaths.ambient_matching_cap_large G H hHG hS M hM.1 k hk hno
  exact sharp_seven_of_matching_cap G H hHG hS M hM k Δ (by omega) hcap hD hno hd

#print axioms sharp_seven_of_matching_cap
#print axioms strong_clique_upper_seven
end StrongCliqueWeighted
