import GainHundredSmallBudget
import DenseRichPair
import SharpGainHalfFewRoots
import SharpExtremalSeven
import SharpGainHundredSingle
import MatchingCapAssembly

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Small-deficit half-K gain via capped missing core degrees. -/
theorem sharp_gain_half_dense_small (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (D : ℕ) (hD : 3*D+6 ≤ k-1)
    (hMissing : ∀ a ∈ A.image O.root,
      ((A.image O.root).filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hSmall : (2*k-1)-A.card ≤ (k-1)/2)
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
  have hSmall' : l ≤ K/2 := hSmall
  have hD' : 3*D+6 ≤ K := hD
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
  have hrich := dense_rich_pair_bound G H hHG M hM.1 O A k l D
    (by change q+l+1 = 2*k; dsimp [n] at hql; omega)
    hno hMissing (by change 2*(l/3+1) ≤ q/2+1; omega)
    (by change 2*(l/3+1)+(3*(l/3+1)-(l+1)) ≤ q; omega)
    (by change 4*D+3+(l/3+1)+(3*(l/3+1)-(l+1)) ≤ q; omega)
  have hcontact : ∀ v, ¬P v →
      ((A.image O.partner).filter (H.Adj v)).card ≤ q/2 := by
    intro v hv
    apply le_trans _ (Nat.le_of_not_gt hv)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA,hxH⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxA,hHG hxH⟩
  have hGain : (100*(K/2))/100 = K/2 := by omega
  have hqHalf : 3*((100*(K/2))/100) ≤ q := by rw [hGain]; omega
  have hB := light_pair_gain_hundred_small H M hM O A (100*(K/2)) n (by omega) hcap hl hqHalf
    P hrich hcontact (fun i hi ↦ (show 2 ≤ 2*k-2 by omega).trans ((hP i).mp hi)) hlight
  rw [hGain] at hB
  change H.edgeFinset.card + l*(K/2) ≤
    (hitEdges H.edgeFinset I).card + l*(2*n-1+(l-2)) at hB
  have hDensity : 2*(l*(2*n-1+(l-2)))+2*n.choose 2 ≤ 2*e+l*(7*(n-1)) := by
    by_cases hQ : k < q
    · have hBound := heavy_core_half_complement_bound G H hHG hstrong I Z k (by omega)
        (by rw [hIC]; omega) (by rw [hIC]; exact hQN) hIZ hheavy hno
      rw [hIC] at hBound
      change 2*q.choose 2 ≤ 2*e+q*(n-q) at hBound
      exact seven_large_total_deficit n q e (by omega) hQN hl
        (seven_large_deficit_arithmetic n q e hQN hBound)
    · have hwin : n-1 ≤ 2*l := by dsimp [n,l] at *; omega
      have hSmall := seven_small_total_deficit n l (by omega) hl (by omega) hwin
      omega
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro s hs
    induction s using Sym2.ind with
    | h a b => exact SimpleGraph.mem_edgeFinset.mpr (hHG (SimpleGraph.mem_edgeFinset.mp hs))
  have hI := selected_incidence_bound G H.edgeFinset I hsub Δ (fun a _ ↦ hd a)
  rw [hIC] at hI
  change (hitEdges H.edgeFinset I).card+e ≤ q*Δ at hI
  have hD : 7*(n-1) ≤ 2*(Δ+K/2) := by
    change 7*K-K/2 ≤ Δ at hdg
    omega
  have hD' := Nat.mul_le_mul_left l hD
  have hR : l*(2*(Δ+K/2)) = 2*(l*Δ)+2*(l*(K/2)) := by ring
  rw [hR] at hD'
  have hsplit : q*Δ+l*Δ = n*Δ := by rw [← Nat.add_mul,hql]
  change H.edgeFinset.card+n.choose 2 ≤ n*Δ
  omega


/-- Double-count the internal edges in the complement of the heavy core. -/
theorem missing_core_handshake (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : Finset W) (D : ℕ)
    (hD : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D) :
    2*(insideEdges Gᶜ.edgeFinset I).card ≤ I.card*D := by
  classical
  let E := insideEdges Gᶜ.edgeFinset I
  have hcut : hitEdges E I = E := by
    ext e
    exact ⟨fun h ↦ (mem_hitEdges.mp h).1, fun he ↦ by
      induction e using Sym2.ind with
      | h a b =>
        exact mem_hitEdges.mpr ⟨he,a,(mem_insideEdges.mp he).2 a (by simp),by simp⟩⟩
  have hinner : insideEdges E I = E := by
    ext e
    exact ⟨fun h ↦ (mem_insideEdges.mp h).1,
      fun he ↦ mem_insideEdges.mpr ⟨he,(mem_insideEdges.mp he).2⟩⟩
  have hsum := sum_incidence_cut E I (fun e he ↦ ambient_no_diagonal Gᶜ e (mem_insideEdges.mp he).1)
  rw [hcut,hinner] at hsum
  have hc : ∀ a ∈ I, (incEdges E a).card ≤ D := by
    intro a ha
    have hEq : (incEdges E a).card = (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card := by
      symm
      apply Finset.card_bij (fun b _ ↦ s(a,b))
      · intro b hb
        have ⟨hbI,hba,hG⟩ := Finset.mem_filter.mp hb
        have hAdj : Gᶜ.Adj a b := ⟨hba.symm,hG⟩
        apply mem_incEdges.mpr
        refine ⟨mem_insideEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hAdj,?_⟩, by simp⟩
        intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hbI
      · intro b _ c _ hh
        rcases Sym2.eq_iff.mp hh with h | h
        · exact h.2
        · exact h.2.trans h.1
      · intro e he
        have hmem := (mem_incEdges.mp he).2
        obtain ⟨b,hb⟩ : ∃ b, s(a,b) = e := by
          induction e using Sym2.ind with
          | h x y =>
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · exact ⟨y,rfl⟩
            · exact ⟨x,Sym2.eq_swap⟩
        subst e
        obtain ⟨hE,hI⟩ := mem_insideEdges.mp (mem_incEdges.mp he).1
        have hAdj : Gᶜ.Adj a b := SimpleGraph.mem_edgeFinset.mp hE
        exact ⟨b,Finset.mem_filter.mpr ⟨hI b (by simp),hAdj.ne.symm,hAdj.2⟩,rfl⟩
    rw [hEq]
    exact hD a ha
  calc
    2*E.card = ∑ a ∈ I, (incEdges E a).card := by omega
    _ ≤ ∑ _a ∈ I, D := Finset.sum_le_sum hc
    _ = I.card*D := by simp

/-- The intermediate half-K branch with bounded missing core degree. -/
theorem sharp_gain_half_dense_middle (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2+1 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (D : ℕ) (hD : 3*D+6 ≤ k-1)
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
  by_cases hSmall : (2*k-1)-A.card ≤ (k-1)/2
  · exact sharp_gain_half_dense_small G H hHG hstrong M hM k Δ hk hcap
      (by omega) hno hd O A D hD hMissing hSmall hlow hP hO
  let K := k-1
  let n := 2*k-1
  let q := A.card
  let l := n-q
  let I := A.image O.root
  let b := (insideEdges Gᶜ.edgeFinset I).card
  have hIC : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hb := missing_core_handshake G I D hMissing
  rw [hIC] at hb
  have hq3 : q ≤ 3*l := by dsimp [q,l,n] at *; omega
  have hL : 4 ≤ l := by dsimp [l,n,q]; omega
  have hD' : 3*D+6 ≤ K := hD
  have hmul := Nat.mul_le_mul_right D hq3
  have hmul' := Nat.mul_le_mul_left l hD'
  have hprod : 3*l*D = l*(3*D) := by ring
  rw [hprod] at hmul
  rw [Nat.mul_add] at hmul'
  have hDbl : K ≤ 2*((K+1)/2+1) := by omega
  have hDbl' := Nat.mul_le_mul_left l hDbl
  rw [show l*(2*((K+1)/2+1)) = 2*(l*((K+1)/2+1)) by ring] at hDbl'
  have hpay : b+1 ≤ l*((K+1)/2+1) := by
    change 2*b ≤ q*D at hb
    omega
  have hdeg : 6*K+((K+1)/2+1) ≤ Δ := by change 7*K-K/2+1 ≤ Δ at hdg; omega
  have hdeg' := Nat.mul_le_mul_left l hdeg
  rw [Nat.mul_add] at hdeg'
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
    omega

/-- Sharp upper bound at the half-K cutoff when a prioritized maximum
matching has capped missing degree among its heavy roots. There is no
matching-cardinality premise. -/
theorem strong_clique_upper_half_capped (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (k Δ D : ℕ) (hk : 201 ≤ k) (hD : 7*(k-1)-(k-1)/2+1 ≤ Δ)
    (hDc : 3*D+6 ≤ k-1)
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
  exact sharp_gain_half_dense_middle G H hHG hS M hM k Δ hk hcap hD hno hd O A
    D hDc hMissing (by omega) hP hO

#print axioms sharp_gain_half_dense_small
#print axioms missing_core_handshake
#print axioms sharp_gain_half_dense_middle
#print axioms strong_clique_upper_half_capped
end StrongCliqueWeighted
