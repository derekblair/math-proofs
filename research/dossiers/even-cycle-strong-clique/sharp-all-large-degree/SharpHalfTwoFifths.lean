import HalfTwoFifthsArithmetic
import SingletonRichPair

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The rich-light-pair windows keep the full missing edge and light binomial budget. -/
theorem sharp_gain_half_two_fifths_rich (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2+1 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (D : ℕ) (hD : 5*D+15 ≤ 2*(k-1))
    (hMissing : ∀ a ∈ A.image O.root,
      ((A.image O.root).filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hSmall : 5*((2*k-1)-A.card) ≤ 3*(k-1))
    (hlow : 2 ≤ (2*k-1)-A.card)
    (hP : ∀ i, i ∈ A ↔ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hO : ∀ i, 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card →
      2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  let K := k-1
  let n := 2*k-1
  let q := A.card
  let l := n-q
  let Z := freeVertices M
  let I := A.image O.root
  let e := (insideEdges G.edgeFinset I).card
  have hn : 7 ≤ n := by dsimp [n]; omega
  have hnK : n = 2*K+1 := by dsimp [n,K]; omega
  have hK : 200 ≤ K := by dsimp [K]; omega
  have hIC : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hq : q ≤ M.card := by simpa [q] using Finset.card_le_card (Finset.subset_univ A)
  have hQN : q ≤ n := hq.trans hcap
  have hql : q+l = n := by dsimp [l]; omega
  have hl : 2 ≤ l := hlow
  have hSmall' : 5*l ≤ 3*K := hSmall
  have hD' : 5*D+15 ≤ 2*K := hD
  have hIZ (x : W) (hx : x ∈ I) : x ∉ Z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    intro hz
    exact (mem_freeVertices M _).mp hz i.val i.property (O.root_mem i)
  have hheavy (x : W) (hx : x ∈ I) : 2*k-2 ≤ (Z.filter (H.Adj x)).card := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hP i).mp hi
  have hlight (i : {e // e ∈ M}) (hi : i ∉ A) :
      (Z.filter (H.Adj (O.root i))).card ≤ n-2 ∧
      (Z.filter (H.Adj (O.partner i))).card ≤ n-2 := by
    have h1 := fun hx ↦ hi ((hP i).mpr hx)
    have h2 := fun hx ↦ h1 (hO i hx)
    dsimp [n]
    change ¬ 2*k-2 ≤ (Z.filter (H.Adj (O.root i))).card at h1
    change ¬ 2*k-2 ≤ (Z.filter (H.Adj (O.partner i))).card at h2
    omega
  let P := fun v : W ↦ q/2 < ((A.image O.partner).filter (G.Adj v)).card
  obtain ⟨hPool,hBlock⟩ := half_two_fifths_geometry K q l D hK (hql.trans hnK) hD' hSmall'
  have hrich := singleton_rich_pair_bound G H hHG M hM.1 O A k l D
    (by change q+l+1 = 2*k; dsimp [n] at hql; omega) hno hMissing hPool hBlock
  have hcontact : ∀ v, ¬P v →
      ((A.image O.partner).filter (H.Adj v)).card ≤ q/2 := by
    intro v hv
    apply le_trans _ (Nat.le_of_not_gt hv)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA,hxH⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxA,hHG hxH⟩
  have hGain : (100*(q/3))/100 = q/3 := by omega
  have hqThird : 3*((100*(q/3))/100) ≤ q := by rw [hGain]; omega
  have hB := light_pair_gain_hundred_small H M hM O A (100*(q/3)) n (by omega) hcap hl hqThird
    P hrich hcontact (fun i hi ↦ (show 2 ≤ 2*k-2 by omega).trans ((hP i).mp hi)) hlight
  rw [hGain] at hB
  change H.edgeFinset.card + l*(q/3) ≤
    (hitEdges H.edgeFinset I).card + l*(2*n-1+(l-2)) at hB
  let b := (insideEdges Gᶜ.edgeFinset I).card
  have hSum := inside_compl_add_inside G I
  rw [hIC] at hSum
  change b+e=q.choose 2 at hSum
  have hbD := missing_core_handshake G I D hMissing
  rw [hIC] at hbD
  change 2*b ≤ q*D at hbD
  have hbL : 2*b ≤ q*l := by
    have hBound := heavy_core_half_complement_bound G H hHG hstrong I Z k (by omega)
        (by rw [hIC]; change k < q; omega) (by rw [hIC]; exact hQN) hIZ hheavy hno
    rw [hIC] at hBound
    change 2*q.choose 2 ≤ 2*e+q*(n-q) at hBound
    change 2*b ≤ q*(n-q)
    omega
  have hPay := half_two_fifths_rich K q l D Δ b hK (hql.trans hnK) hD' hSmall' hdg hbD hbL
  have hIdentity := density_sensitive_choose_identity n q l hql hl
  have hN : 3*(n-1)=6*K := by omega
  rw [hN] at hIdentity
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro s hs
    induction s using Sym2.ind with
    | h a b => exact SimpleGraph.mem_edgeFinset.mpr (hHG (SimpleGraph.mem_edgeFinset.mp hs))
  have hI := selected_incidence_bound G H.edgeFinset I hsub Δ (fun a _ ↦ hd a)
  rw [hIC] at hI
  change (hitEdges H.edgeFinset I).card+e ≤ q*Δ at hI
  have hsplit : q*Δ+l*Δ = n*Δ := by rw [← Nat.add_mul,hql]
  change H.edgeFinset.card+n.choose 2 ≤ n*Δ
  omega


theorem sharp_gain_half_two_fifths_middle (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2+1 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (D : ℕ) (hD : 5*D+15 ≤ 2*(k-1))
    (hMissing : ∀ a ∈ A.image O.root,
      ((A.image O.root).filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hlow : 2 ≤ (2*k-1)-A.card)
    (hP : ∀ i, i ∈ A ↔ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hO : ∀ i, 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card →
      2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card) :
    H.edgeFinset.card+(2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  by_cases hFew : A.card ≤ k
  · exact sharp_gain_half_few_roots G H hHG M hM k Δ (by omega) hcap hdg hd O A hFew hP hO
  by_cases hSmall : 5*((2*k-1)-A.card) ≤ 3*(k-1)
  · exact sharp_gain_half_two_fifths_rich G H hHG hstrong M hM k Δ hk hcap
      hdg hno hd O A D hD hMissing hSmall hlow hP hO
  let K := k-1
  let n := 2*k-1
  let q := A.card
  let l := n-q
  let I := A.image O.root
  let b := (insideEdges Gᶜ.edgeFinset I).card
  have hIC : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hb := missing_core_handshake G I D hMissing
  rw [hIC] at hb
  have hL : 4 ≤ l := by dsimp [l,n,q]; omega
  have hK : 200 ≤ K := by dsimp [K]; omega
  have hqM : A.card ≤ M.card := by simpa using Finset.card_le_card (Finset.subset_univ A)
  have hql : q+l=2*K+1 := by dsimp [q,l,n,K]; omega
  change 2*b ≤ q*D at hb
  have hPay := half_two_fifths_large K q l D Δ b hK hql hD
    (by dsimp [K,l,n,q]; omega) hdg hb
  have hN : 3*(n-1)=6*K := by dsimp [n,K]; omega
  apply density_sensitive_upper G H hHG M hM O A n Δ (by dsimp [n]; omega) hcap hL hd
  · intro i hi
    exact (show 2 ≤ 2*k-2 by omega).trans ((hP i).mp hi)
  · intro i hi
    have h1 := fun hx ↦ hi ((hP i).mpr hx)
    have h2 := fun hx ↦ h1 (hO i hx)
    change ¬ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card at h1
    change ¬ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card at h2
    dsimp [n]
    omega
  · change l*(3*(n-1))+b+(if 2 ≤ q then 1 else 6) ≤ l*Δ
    rw [hN,if_pos (show 2 ≤ q by dsimp [q]; omega)]
    exact hPay

/-- Sharp upper bound at the half-K cutoff when a prioritized maximum
matching has capped missing degree among its heavy roots. There is no
matching-cardinality premise. -/
theorem strong_clique_upper_half_two_fifths (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (k Δ D : ℕ) (hk : 201 ≤ k) (hD : 7*(k-1)-(k-1)/2+1 ≤ Δ)
    (hDc : 5*D+15 ≤ 2*(k-1))
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (hP : ∀ i, i ∈ A ↔ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hO : ∀ i, 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card →
      2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hMissing : ∀ a ∈ A.image O.root,
      ((A.image O.root).filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D) :
    H.edgeFinset.card+(2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  let Z := freeVertices M
  have hcap := PairPaths.ambient_matching_cap_large G H hHG hS M hM.1 k (by omega) hno
  have hq : A.card ≤ M.card := by
    simpa using Finset.card_le_card (Finset.subset_univ A)
  by_cases hAll : A.card = 2*k-1
  · have hA : A = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ A)
      simpa [hAll] using hcap
    let I := A.image O.root
    have hIC : I.card = A.card := Finset.card_image_of_injective _ (O.root_injective hM.1)
    have hZ : ∀ z ∈ Z, FreeOf M z := fun z hz ↦ (mem_freeVertices M z).mp hz
    have hIZ (x : W) (hx : x ∈ I) : x ∉ Z := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      intro hz
      exact hZ _ hz i.val i.property (O.root_mem i)
    have hHeavy (a : W) (ha : a ∈ I) : 2*k-2 ≤ (Z.filter (H.Adj a)).card := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact (hP i).mp hi
    have hroot : ∀ e ∈ M, ∃ a ∈ I, ∃ b, e = s(a,b) := by
      intro e he
      let i : {e // e ∈ M} := ⟨e,he⟩
      exact ⟨O.root i,Finset.mem_image.mpr ⟨i,by simp [hA],rfl⟩,O.partner i,O.edge_eq i⟩
    exact sharp_from_all_matched_heavy G H hHG hS M hM I Z k Δ (by omega)
      (hIC.trans hAll) hIZ hZ hroot hHeavy hno (fun a _ ↦ hd a)
  by_cases hOne : A.card+1 = 2*k-1
  · exact sharp_gain_hundred_single_deficit G H hHG hS M hM k Δ (by omega) hcap
      (by omega) hno hd O A hOne hP hO
  exact sharp_gain_half_two_fifths_middle G H hHG hS M hM k Δ hk hcap hD hno hd O A
    D hDc hMissing (by omega) hP hO

#print axioms sharp_gain_half_two_fifths_rich
#print axioms sharp_gain_half_two_fifths_middle
#print axioms strong_clique_upper_half_two_fifths
end StrongCliqueWeighted
