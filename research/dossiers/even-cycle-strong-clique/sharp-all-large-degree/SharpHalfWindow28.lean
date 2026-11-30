import SingletonMatchingContact
import SmallWindow28Geometry
import GainHundredCoverSplit
import GainHundredSmallBudget
import GainHundredCoverPorts
import SharpExtremalSeven

namespace StrongCliqueWeighted
open scoped BigOperators
variable {W V : Type*} [DecidableEq W] [Fintype W] [DecidableEq V] [Fintype V]

theorem high_missing_set_bound_twentieth (B : SimpleGraph V) [DecidableRel B.Adj] (I : Finset V)
    (l : ℕ) (hl : 0 < l)
    (hpath : ∀ t, PathDensity.InSetPath B.Adj I t → t.length ≤ l+1) :
    let X := I.filter fun x ↦ (7*I.card)/20 < (I.filter (B.Adj x)).card
    7*X.card < 20*l := by
  classical
  let D := (7*I.card)/20
  let X := I.filter fun x ↦ D < (I.filter (B.Adj x)).card
  have h₁ : X.card*(D+1) ≤ ∑ x ∈ X, (I.filter (B.Adj x)).card := by
    calc
      X.card*(D+1) = ∑ _ ∈ X, (D+1) := by simp
      _ ≤ ∑ x ∈ X, (I.filter (B.Adj x)).card := by
        apply Finset.sum_le_sum
        intro x hx
        change x ∈ I.filter (fun u ↦ D < (I.filter (B.Adj u)).card) at hx
        exact Nat.succ_le_of_lt (Finset.mem_filter.mp hx).2
  have h₂ : (∑ x ∈ X, (I.filter (B.Adj x)).card) ≤
      ∑ x ∈ I, (I.filter (B.Adj x)).card := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
  rw [sum_local_degree_eq_twice] at h₂
  have h₃ := (h₁.trans h₂).trans (PathDensity.erdos_gallai_path_in_finset B I l hpath)
  rw [Nat.mul_comm X.card (D+1)] at h₃
  exact seven_twentieth_removed_lt I.card l X.card hl h₃

theorem sharp_gain_half_cover28 (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (C : Finset W) (r : ℕ)
    (hSmall : (2*k-1)-A.card ≤ (k-1)/28)
    (hlow : 2 ≤ (2*k-1)-A.card)
    (hRemoved : 7*r < 20*((2*k-1)-A.card))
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
  obtain ⟨hqk,hlk,hqK,hb,hFree,hRich,_,_,_⟩ := small_window28_geometry K q l r C.card
    hK hl (by omega) (hql.trans hnK) hRemoved hCard
  have hlk' : l ≤ k := by dsimp [K] at hlk; omega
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

theorem sharp_gain_half_matching28 (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (X : Finset W) (N : Finset (Sym2 W))
    (hSmall : (2*k-1)-A.card ≤ (k-1)/28)
    (hlow : 2 ≤ (2*k-1)-A.card)
    (hRemoved : 7*X.card < 20*((2*k-1)-A.card))
    (hX : X ⊆ A.image O.root)
    (hLowDegree : ∀ x ∈ (A.image O.root) \ X,
      (((A.image O.root) \ X).filter (fun y ↦ y ≠ x ∧ ¬G.Adj x y)).card ≤ (7*A.card)/20)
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
  let D := (7*q)/20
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
  have hlt : l ≤ K/28 := hSmall
  have hr : 7*r < 20*l := hRemoved
  obtain ⟨hqk,_,hqK,_,_,_,hrQ,hmK',hDq⟩ := small_window28_geometry K q l r 0
    hK hl (by omega) (hql.trans hnK) hr (by omega)
  have hXC : r ≤ q := by
    have hh := Finset.card_le_card hX
    rwa [hIC] at hh
  have hSC : S.card = q-r := by
    change (I \ X).card = q-r
    rw [Finset.card_sdiff_of_subset hX,hIC]
  have hmK : m ≤ k := by dsimp [m]; omega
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
  have hmN : m+2 ≤ N.card := by
    change l+r ≤ N.card at hNC
    dsimp [m]
    omega
  have hSpace : 2*D+3*(m+1) ≤ S.card := by
    rw [hSC]
    dsimp [m,D]
    omega
  have hLen : S.card+m+3=2*k := by rw [hSC]; dsimp [m,n] at *; omega
  have hPool : ∀ a ∈ S, ∀ b ∈ S, Gᶜ.Adj a b →
      m ≤ (Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)).card := by
    intro a ha b hb hab
    have ha' := (Finset.mem_sdiff.mp ha).1
    have hb' := (Finset.mem_sdiff.mp hb).1
    obtain ⟨hne,hnab⟩ := (SimpleGraph.compl_adj G _ _).mp hab
    exact hmK.trans (common_free_pool_card G H hHG hstrong Z a b k
      (by omega) hne (hIZ _ ha') (hIZ _ hb') hnab (hheavy _ ha') (hheavy _ hb') hno)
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
        have hg := singleton_light_port_contact_cap G H hHG M hM.1 O A X Z
          (fun z hz ↦ (mem_freeVertices M z).mp hz) i hiA v hv k N hN hNS D m hmN hSZ hLowDegree hSpace hLen hPool hno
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

theorem sharp_gain_half_window28 (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (hSmall : (2*k-1)-A.card ≤ (k-1)/28)
    (hlow : 2 ≤ (2*k-1)-A.card)
    (hP : ∀ i, i ∈ A ↔ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hO : ∀ i, 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card →
      2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  let I := A.image O.root
  let Z := freeVertices M
  let l := (2*k-1)-A.card
  letI : DecidableRel (Gᶜ).Adj := Classical.decRel _
  let X := I.filter fun x ↦ (7*I.card)/20 < (I.filter ((Gᶜ).Adj x)).card
  have hIC : I.card = A.card := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hQN : A.card ≤ 2*k-1 := (by simpa using Finset.card_le_card (Finset.subset_univ A) : A.card ≤ M.card).trans hcap
  have hql : A.card+l = 2*k-1 := by dsimp [l]; omega
  have hqk : k < I.card := by rw [hIC]; omega
  have hI : I.card ≤ 2*k-1 := by rw [hIC]; exact hQN
  have hIZ (x : W) (hx : x ∈ I) : x ∉ Z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    intro hz
    exact (mem_freeVertices M _).mp hz i.val i.property (O.root_mem i)
  have hheavy (x : W) (hx : x ∈ I) : 2*k-2 ≤ (Z.filter (H.Adj x)).card := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hP i).mp hi
  have hPath : ∀ p, PathDensity.InSetPath (Gᶜ).Adj I p → p.length ≤ l+1 := by
    intro p hp
    obtain ⟨hn,hchain,hmem⟩ := hp
    let t := p.attach.map
      (fun a ↦ (⟨a.val, hmem a.val a.property⟩ : {x : W // x ∈ I}))
    have hmap : t.map Subtype.val = p := by
      change List.map Subtype.val (List.map _ p.attach) = p
      rw [List.map_map]
      change p.attach.map (fun i ↦ id i.val) = p
      rw [List.attach_map_val, List.map_id]
    have hnd : t.Nodup := List.Nodup.of_map Subtype.val (by simpa [hmap] using hn)
    have hmissing : t.IsChain (fun a b ↦ ¬ G.Adj a.val b.val) := by
      rw [← List.isChain_map (R := fun a b ↦ ¬ G.Adj a b) Subtype.val, hmap]
      exact hchain.imp (fun a b h ↦ (SimpleGraph.compl_adj G a b).mp h |>.2)
    have ht : t.length = p.length := by
      simpa only [List.length_map] using congrArg List.length hmap
    have hp' := no_long_missing_path_on_heavy_core G H hHG hstrong I Z k
      (by omega) hqk hI hIZ hheavy hno t hnd hmissing
    omega
  have hRemoved : 7*X.card < 20*l :=
    high_missing_set_bound_twentieth Gᶜ I l (by omega) hPath
  have hXI : X ⊆ I := Finset.filter_subset _ _
  rcases finite_cover_or_matching Gᶜ I X hXI l with ⟨C,hCI,hCC,hFree⟩ | ⟨N,hN,hNC,hNS⟩
  · have hClique : ∀ x ∈ I \ C, ∀ y ∈ I \ C, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      by_contra hA
      exact hFree x hx y hy ((SimpleGraph.compl_adj G x y).mpr ⟨hxy,hA⟩)
    exact sharp_gain_half_cover28 G H hHG hstrong M hM k Δ hk hcap hdg hno hd O A
      C X.card hSmall hlow hRemoved hCC hCI hClique hPath hP hO
  · have hLow : ∀ x ∈ I \ X,
        ((I \ X).filter (fun y ↦ y ≠ x ∧ ¬G.Adj x y)).card ≤ (7*A.card)/20 := by
      intro x hx
      obtain ⟨hxI,hxX⟩ := Finset.mem_sdiff.mp hx
      have hD : (I.filter ((Gᶜ).Adj x)).card ≤ (7*I.card)/20 :=
        Nat.le_of_not_gt (fun h ↦ hxX (Finset.mem_filter.mpr ⟨hxI,h⟩))
      rw [hIC] at hD
      apply le_trans (Finset.card_le_card ?_) hD
      intro y hy
      obtain ⟨hyS,hyx,hNxy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyS).1,
        (SimpleGraph.compl_adj G x y).mpr ⟨hyx.symm,hNxy⟩⟩
    exact sharp_gain_half_matching28 G H hHG hstrong M hM k Δ hk hcap hdg hno hd
      O A X N hSmall hlow hRemoved hXI hLow hN hNC hNS hP hO

#print axioms sharp_gain_half_window28
end StrongCliqueWeighted
