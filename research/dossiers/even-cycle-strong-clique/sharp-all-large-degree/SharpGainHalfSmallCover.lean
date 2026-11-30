import GainHundredSmallBudget
import GainHundredCoverPorts

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Degree bound for the small-cover alternative, with the
half-K gain. The missing-edge cover is supplied. -/
theorem sharp_gain_half_small_cover (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (C : Finset W) (r : ℕ)
    (hSmall : (2*k-1)-A.card ≤ 2*((k-1)/100)+1)
    (hlow : 2 ≤ (2*k-1)-A.card)
    (hRemoved : 21*r < 100*((2*k-1)-A.card))
    (hCard : C.card+2 ≤ 2*((2*k-1)-A.card)+3*r)
    (hC : C ⊆ A.image O.root)
    (hClique : ∀ x ∈ (A.image O.root) \ C, ∀ y ∈ (A.image O.root) \ C,
      x ≠ y → G.Adj x y)
    (hPath : ∀ t, PathDensity.InSetPath (Gᶜ).Adj (A.image O.root) t →
      t.length ≤ (2*k-1)-A.card+1)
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
  obtain ⟨hqk,hlk,_,hb,hRich,hFree,_,hqK⟩ := gain_hundred_small_geometry K l q r C.card
    hK hl hSmall (hql.trans hnK) hRemoved hCard
  have hlk' : l ≤ k := by
    have he : K+1 = k := by dsimp [K]; omega
    exact he ▸ hlk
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
  have hrich := cover_rich_pair_bound G H hHG hstrong M hM.1 O A C k l
    (by omega) hl hlk' (by change q+l+1 = 2*k; dsimp [n] at hql; omega)
    (fun i hi ↦ (hP i).mp hi) hno hC hClique hPath hb hFree hRich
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

#print axioms sharp_gain_half_small_cover
end StrongCliqueWeighted
