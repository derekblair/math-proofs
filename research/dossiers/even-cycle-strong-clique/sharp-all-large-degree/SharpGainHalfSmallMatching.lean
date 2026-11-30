import SharpGainHalfSmallCover
import DenseBlockReturn

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- In the dense matching alternative the exact path and four-edge return
make every light slot nonrich. This proves the half-K upper
bound for that alternative, once the low missing matching is supplied. -/
theorem sharp_gain_half_small_matching (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (X : Finset W) (N : Finset (Sym2 W))
    (hSmall : (2*k-1)-A.card ≤ 2*((k-1)/100)+1)
    (hlow : 2 ≤ (2*k-1)-A.card)
    (hRemoved : 21*X.card < 100*((2*k-1)-A.card))
    (hX : X ⊆ A.image O.root)
    (hLowDegree : ∀ x ∈ (A.image O.root) \ X,
      (((A.image O.root) \ X).filter (fun y ↦ y ≠ x ∧ ¬G.Adj x y)).card ≤ (21*A.card)/100)
    (hN : EdgeMatching Gᶜ N)
    (hNC : (2*k-1)-A.card+X.card ≤ N.card)
    (hNS : ∀ e ∈ N, ∀ x ∈ e, x ∈ (A.image O.root) \ X)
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
  let S := I \ X
  let r := X.card
  let m := l+r-2
  let D := (21*q)/100
  let e := (insideEdges G.edgeFinset I).card
  have hn : 7 ≤ n := by dsimp [n]; omega
  have hnK : n = 2*K+1 := by dsimp [n,K]; omega
  have hK : 200 ≤ K := by dsimp [K]; omega
  have hKk : K+1 = k := by dsimp [K]; omega
  have hIC : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hq : q ≤ M.card := by simpa [q] using Finset.card_le_card (Finset.subset_univ A)
  have hQN : q ≤ n := hq.trans hcap
  have hql : q+l = n := by dsimp [l]; omega
  have hl : 2 ≤ l := hlow
  have hlt : l ≤ 2*(K/100)+1 := hSmall
  have hr : 21*r < 100*l := hRemoved
  obtain ⟨hqk,_,hDq,_,_,_,_,hqK⟩ := gain_hundred_small_geometry K l q r 0
    hK hl hlt (hql.trans hnK) hr (by omega)
  have hSC : S.card = q-r := by
    change (I \ X).card = q-r
    rw [Finset.card_sdiff_of_subset hX,hIC]
  have hmK : m ≤ k := by dsimp [m]; omega
  have hrQ : r+1 ≤ q/2 := by omega
  have hIZ (x : W) (hx : x ∈ I) : x ∉ Z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    intro hz
    exact (mem_freeVertices M _).mp hz i.val i.property (O.root_mem i)
  have hSZ : Disjoint S Z :=
    Finset.disjoint_left.mpr (fun _ hx hz ↦ hIZ _ (Finset.mem_sdiff.mp hx).1 hz)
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
  have hPathAvailable (x : W) (hx : x ∈ S) (y : W) (hy : y ∈ S) (hxy : x ≠ y) :
      ∃ p : List W, PathDensity.InSetPath G.Adj (S∪Z) p ∧ p.length+3=2*k ∧
        p.head?=some x ∧ p.getLast?=some y := by
    have hmN : m+2 ≤ N.card := by
      change l+r ≤ N.card at hNC
      dsimp [m]
      omega
    have hDs : 4*D+3+m ≤ S.card := by
      change 4*D+l+2*r+1 ≤ q at hDq
      dsimp [m]
      omega
    obtain ⟨p,hpath,hpL,hph,hpl⟩ := dense_ambient_path_of_missing_matching
      G S Z hSZ N hN hNS D hLowDegree x y hx hy hxy m hmN hDs (by
        intro a ha b hb hab
        have ha' := (Finset.mem_sdiff.mp ha).1
        have hb' := (Finset.mem_sdiff.mp hb).1
        obtain ⟨hne,hnab⟩ := (SimpleGraph.compl_adj G _ _).mp hab
        exact hmK.trans (common_free_pool_card G H hHG hstrong Z a b k
          (by omega) hne (hIZ _ ha') (hIZ _ hb') hnab (hheavy _ ha') (hheavy _ hb') hno))
    refine ⟨p,hpath,?_,hph,hpl⟩
    dsimp [m] at hpL
    omega
  let P : W → Prop := fun v ↦ q/2 < ((A.image O.partner).filter (G.Adj v)).card
  have hRare : (((Finset.univ : Finset {e // e ∈ M}) \ A).filter
      fun i ↦ P (O.root i) ∨ P (O.partner i)).card ≤ l/3 := by
    have he : (((Finset.univ : Finset {e // e ∈ M}) \ A).filter
        fun i ↦ P (O.root i) ∨ P (O.partner i)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hiB,hiP⟩ := Finset.mem_filter.mp hi
      have hiA := (Finset.mem_sdiff.mp hiB).2
      have bound (v : W) (hv : v ∈ i.val) : ¬P v := by
        have hg := dense_light_port_contact_cap G H hHG M hM.1 O A X Z
          (fun z hz ↦ (mem_freeVertices M z).mp hz) i hiA v hv k hPathAvailable hno
        change ((A.image O.partner).filter (G.Adj v)).card ≤ r+1 at hg
        exact Nat.not_lt_of_ge (hg.trans hrQ)
      exact hiP.elim (bound _ (O.root_mem i)) (bound _ (O.partner_mem i))
    rw [he]
    simp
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
    P hRare hcontact (fun i hi ↦ (show 2 ≤ 2*k-2 by omega).trans ((hP i).mp hi)) hlight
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

#print axioms sharp_gain_half_small_matching
end StrongCliqueWeighted
