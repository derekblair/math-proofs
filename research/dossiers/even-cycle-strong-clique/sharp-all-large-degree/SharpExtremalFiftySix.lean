import SharpHalfWindow28
import GeneralAttainment
import MatchingCapAssembly
import SharpGainHundredSingle
import SharpGainHalfFewRoots

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Uniform sharp cutoff with the singleton-reservoir improvement. -/
theorem strong_clique_upper_fifty_six (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (k Δ : ℕ) (hk : 201 ≤ k) (hD : 7*(k-1)-(k-1)/56+1 ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card+(2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  let K := k-1
  have hK : 200 ≤ K := by dsimp [K]; omega
  obtain ⟨M,hM⟩ := exists_max_edge_matching H
  have hcap := PairPaths.ambient_matching_cap_large G H hHG hS M hM.1 k (by omega) hno
  let Z := freeVertices M
  let P : W → Prop := fun x ↦ 2*k-2 ≤ (Z.filter (H.Adj x)).card
  obtain ⟨O,hO⟩ := MatchingOrientation.exists_prioritized M P
  let A : Finset {e // e ∈ M} := Finset.univ.filter (fun i ↦ P (O.root i))
  have hP : ∀ i, i ∈ A ↔ 2*k-2 ≤ (Z.filter (H.Adj (O.root i))).card := by
    intro i
    simp [A,P]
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
  by_cases hFew : A.card ≤ k
  · exact sharp_gain_half_few_roots G H hHG M hM k Δ (by omega) hcap (by omega) hd O A hFew hP hO
  by_cases hSmall : (2*k-1)-A.card ≤ (k-1)/28
  · exact sharp_gain_half_window28 G H hHG hS M hM k Δ hk hcap (by omega) hno hd
      O A hSmall (by omega) hP hO
  let n := 2*k-1
  let q := A.card
  let l := n-q
  let I := A.image O.root
  let b := (insideEdges Gᶜ.edgeFinset I).card
  have hIC : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hqn : q ≤ n := hq.trans hcap
  have hql : q+l=2*K+1 := by dsimp [q,l,n,K]; omega
  have hZ (x : W) (hx : x ∈ I) : x ∉ Z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    intro hz
    exact (mem_freeVertices M _).mp hz i.val i.property (O.root_mem i)
  have hHeavy (x : W) (hx : x ∈ I) : 2*k-2 ≤ (Z.filter (H.Adj x)).card := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hP _).mp hi
  have hEG := heavy_core_half_complement_bound G H hHG hS I Z k (by omega)
    (by rw [hIC]; exact Nat.lt_of_not_ge hFew) (by rw [hIC]; exact hqn) hZ hHeavy hno
  rw [hIC] at hEG
  change 2*q.choose 2 ≤ 2*(insideEdges G.edgeFinset I).card+q*l at hEG
  have hSum := inside_compl_add_inside G I
  rw [hIC] at hSum
  change b+(insideEdges G.edgeFinset I).card=q.choose 2 at hSum
  have hB : 2*b ≤ q*l := by omega
  have hql' : q ≤ 2*(K-K/56) := by
    have hl' : K/28 < l := Nat.lt_of_not_ge hSmall
    omega
  have hm := Nat.mul_le_mul_right l hql'
  rw [show 2*(K-K/56)*l = 2*(l*(K-K/56)) by ring] at hm
  have hdg : 6*K + (K-K/56)+1 ≤ Δ := by change 7*K-K/56+1 ≤ Δ at hD; omega
  have hm' := Nat.mul_le_mul_left l hdg
  simp only [Nat.mul_add,Nat.mul_one] at hm'
  have hN : 3*(n-1)=6*K := by dsimp [n,K]; omega
  apply density_sensitive_upper G H hHG M hM O A n Δ (by dsimp [n]; omega)
    hcap (by change 4 ≤ l; have hl' : K/28 < l := Nat.lt_of_not_ge hSmall; omega) hd
  · intro i hi
    exact (show 2 ≤ 2*k-2 by omega).trans ((hP i).mp hi)
  · intro i hi
    have h1 := fun hx ↦ hi ((hP i).mpr hx)
    have h2 := fun hx ↦ h1 (hO i hx)
    change ¬ 2*k-2 ≤ (Z.filter (H.Adj (O.root i))).card at h1
    change ¬ 2*k-2 ≤ (Z.filter (H.Adj (O.partner i))).card at h2
    change (Z.filter (H.Adj (O.root i))).card ≤ n-2 ∧
      (Z.filter (H.Adj (O.partner i))).card ≤ n-2
    dsimp [n]
    omega
  · change l*(3*(n-1))+b+(if 2 ≤ q then 1 else 6) ≤ l*Δ
    rw [hN,if_pos (show 2 ≤ q by dsimp [q]; omega)]
    have hl' : K/28 < l := Nat.lt_of_not_ge hSmall
    omega

theorem strong_clique_attainment_fifty_six (k Δ : ℕ) (hk : 201 ≤ k)
    (hD : 7*(k-1)-(k-1)/56+1 ≤ Δ) :
    let n := 2*k-1
    let r := Δ-(n-1)
    let G := Hairy.graph n r
    (∀ v, G.degree v ≤ Δ) ∧ StrongSelection G G ∧
      (¬ ∃ x : Hairy.V n r, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) ∧
      G.edgeFinset.card+n.choose 2 = n*Δ := by
  exact Hairy.attaining_graph k Δ (by omega) (by omega)

#print axioms strong_clique_upper_fifty_six
#print axioms strong_clique_attainment_fifty_six
end StrongCliqueWeighted
