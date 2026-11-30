import GainHundredSinglePaths
import GainHundredBoundedLightPair

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The deficit-one branch at a degree cutoff sufficient for the
one-percent theorem. Only the local missing degree one is needed,
not the sharper global bound of at most one missing edge. -/
theorem sharp_gain_hundred_single_deficit (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 4 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 5*(k-1)+1 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (hA : A.card+1 = 2*k-1)
    (hP : ∀ i, i ∈ A ↔ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hO : ∀ i, 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card →
      2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  let I := A.image O.root
  let Z := freeVertices M
  let n := 2*k-1
  let q := A.card
  let e := (insideEdges G.edgeFinset I).card
  have hIC : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hqn : q+1 = n := hA
  have hqM : q ≤ M.card := by simpa [q] using Finset.card_le_card (Finset.subset_univ A)
  have hZ : ∀ z ∈ Z, FreeOf M z := fun z hz ↦ (mem_freeVertices M z).mp hz
  have hIZ (x : W) (hx : x ∈ I) : x ∉ Z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    intro hz
    exact hZ _ hz i.val i.property (O.root_mem i)
  have hHeavy (i : {e // e ∈ M}) (hi : i ∈ A) :
      2*k-2 ≤ (Z.filter (H.Adj (O.root i))).card := (hP i).mp hi
  have hHI (x : W) (hx : x ∈ I) : 2*k-2 ≤ (Z.filter (H.Adj x)).card := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hHeavy i hi
  have hI : I.card+1 = 2*k-1 := by rw [hIC]; exact hA
  have hthin := single_deficit_thin_core G H hHG hstrong I Z k (by omega) hI hIZ hHI hno
  have hPaths : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      ∃ p : List W, PathDensity.InSetPath G.Adj (I∪Z) p ∧
        p.length+3=2*k ∧ p.head?=some x ∧ p.getLast?=some y := by
    intro x hx y hy hxy
    obtain ⟨p,hp,hlen,hph,hpl⟩ := thin_complement_path_omit_one G I (by omega)
      hthin x hx y hy hxy
    exact ⟨p,⟨hp.1,hp.2.1,fun a ha ↦ Finset.mem_union_left _ (hp.2.2 a ha)⟩,
      by omega,hph,hpl⟩
  have hPair (i : {e // e ∈ M}) (hi : i ∉ A) :
      (Z.filter (H.Adj (O.root i))).card + (Z.filter (H.Adj (O.partner i))).card +
      ((A.image O.partner).filter (H.Adj (O.root i))).card +
      ((A.image O.partner).filter (H.Adj (O.partner i))).card ≤ n-1 := by
    have hLight1 : (Z.filter (H.Adj (O.root i))).card ≤ n-2 := by
      have hn : ¬2*k-2 ≤ (Z.filter (H.Adj (O.root i))).card := fun h ↦ hi ((hP i).mpr h)
      dsimp [n]
      omega
    have hLight2 : (Z.filter (H.Adj (O.partner i))).card ≤ n-2 := by
      have hn : ¬2*k-2 ≤ (Z.filter (H.Adj (O.partner i))).card :=
        fun h ↦ hi ((hP i).mpr (hO i h))
      dsimp [n]
      omega
    have hport (v : W) (hv : v ∈ i.val) :
        ((A.image O.partner).filter (H.Adj v)).card ≤ 1 := by
      have h := dense_light_port_contact_cap G H hHG M hM.1 O A ∅ Z hZ i hi v hv k
        (by simpa only [Finset.sdiff_empty,I] using hPaths) hno
      simp only [Finset.card_empty, Nat.zero_add] at h
      apply le_trans (Finset.card_le_card ?_) h
      intro y hy
      obtain ⟨hyA,hyH⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyA,hHG hyH⟩
    have hcost := bounded_light_pair_cost H M hM O Z hZ A
      (fun i hi ↦ (show 2 ≤ 2*k-2 by omega).trans (hHeavy i hi))
      (n-2) 1 (by dsimp [n]; omega) i hi hLight1 hLight2 (by
        rintro v (rfl | rfl)
        · exact hport _ (O.root_mem i)
        · exact hport _ (O.partner_mem i))
    have he : max (n-2) 1 = n-2 := max_eq_left (by dsimp [n]; omega)
    rw [he] at hcost
    omega
  have hZA : Z = (Finset.univ : Finset W) \ matchedVertices M O := freeVertices_eq_sdiff M O
  have hCost := coupled_nonheavy_with_cost H M hM O A (n-1)
    (by simpa only [← hZA] using fun i hi ↦ (show 2 ≤ 2*k-2 by omega).trans (hHeavy i hi))
    (by simpa only [← hZA] using hPair)
  change H.edgeFinset.card ≤ (hitEdges H.edgeFinset I).card +
    (2*(M.card-q)).choose 2+(M.card-q)*(n-1) at hCost
  have hmono := Nat.choose_le_choose 2 (show 2*(M.card-q) ≤ 2 by omega)
  have hm := Nat.mul_le_mul_right (n-1) (show M.card-q ≤ 1 by omega)
  norm_num at hmono
  simp only [one_mul] at hm
  have hOmitted : H.edgeFinset.card ≤ (hitEdges H.edgeFinset I).card+n := by omega
  have hDensity := heavy_core_single_deficit_density G H hHG hstrong I Z k
    (by omega) hI hIZ hHI hno
  rw [hIC] at hDensity
  change 2*q.choose 2 ≤ 2*e+q at hDensity
  have hSub : H.edgeFinset ⊆ G.edgeFinset := by
    intro s hs
    induction s using Sym2.ind with
    | h a b => exact SimpleGraph.mem_edgeFinset.mpr (hHG (SimpleGraph.mem_edgeFinset.mp hs))
  have hInc := selected_incidence_bound G H.edgeFinset I hSub Δ (fun a _ ↦ hd a)
  rw [hIC] at hInc
  change (hitEdges H.edgeFinset I).card+e ≤ q*Δ at hInc
  have hPascal : n.choose 2 = q.choose 2+q := by
    rw [←hqn,show (2:ℕ)=1+1 by decide,Nat.choose_succ_succ]
    simp [Nat.add_comm]
  have hSplit : n*Δ = q*Δ+Δ := by rw [←hqn,Nat.add_mul,one_mul]
  change H.edgeFinset.card+n.choose 2 ≤ n*Δ
  rw [hPascal,hSplit]
  dsimp [n] at hqn hOmitted
  omega

#print axioms sharp_gain_hundred_single_deficit
end StrongCliqueWeighted
