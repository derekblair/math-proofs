import SharpGainHundredSmall
import SharpGainHundredLargeDeficit
import SharpGainHundredSingle
import SharpExtremalNextDegree
import GeneralAttainment

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The sharp strong-clique upper bound for all finite even-cycle-free
graphs at the improved uniform cutoff. -/
theorem strong_clique_upper_hundred (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (k Δ : ℕ) (hk : 4 ≤ k) (hD : 7*(k-1)-max 1 ((k-1)/100) ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card+(2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  by_cases hK : 201 ≤ k
  · rw [max_eq_right (by omega : 1 ≤ (k-1)/100)] at hD
    obtain ⟨M,hM⟩ := exists_max_edge_matching H
    have hcap := PairPaths.ambient_matching_cap_large G H hHG hS M hM.1 k hk hno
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
    · exact sharp_gain_hundred_single_deficit G H hHG hS M hM k Δ hk hcap
        (by omega) hno hd O A hOne hP hO
    by_cases hSmall : (2*k-1)-A.card ≤ 2*((k-1)/100)+1
    · exact sharp_gain_hundred_small_deficit G H hHG hS M hM k Δ hK hcap
        hD hno hd O A hSmall (by omega) hP hO
    · exact sharp_gain_hundred_large_deficit G H hHG hS M hM k Δ hK hcap
        hD hno hd O A (by omega) hP hO
  · rw [max_eq_left (by omega : (k-1)/100 ≤ 1)] at hD
    exact strong_clique_upper_next_degree G H hHG hS k Δ hk hD hno hd

/-- An explicit finite extremizer in exactly the same degree range. -/
theorem strong_clique_attainment_hundred (k Δ : ℕ) (hk : 4 ≤ k)
    (hD : 7*(k-1)-max 1 ((k-1)/100) ≤ Δ) :
    let n := 2*k-1
    let r := Δ-(n-1)
    let G := Hairy.graph n r
    (∀ v, G.degree v ≤ Δ) ∧ StrongSelection G G ∧
      (¬ ∃ x : Hairy.V n r, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) ∧
      G.edgeFinset.card+n.choose 2 = n*Δ := by
  apply Hairy.attaining_graph k Δ (by omega)
  rcases le_total ((k-1)/100) 1 with h | h
  · rw [max_eq_left h] at hD
    omega
  · rw [max_eq_right h] at hD
    omega

#print axioms strong_clique_upper_hundred
#print axioms strong_clique_attainment_hundred
end StrongCliqueWeighted
