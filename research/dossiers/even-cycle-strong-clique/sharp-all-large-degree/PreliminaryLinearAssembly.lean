import PathDegeneracy
import QuadraticAssembly

namespace StrongCliqueWeighted

variable {W : Type*} [DecidableEq W]

theorem core_deficit_arithmetic (n q e : ℕ) (hn : 3 ≤ n) (hqn : q < n)
    (he : q.choose 2 ≤ e + q*(n-q)) :
    n.choose 2 ≤ e + (n-q)*(2*(n-1)) := by
  have h := int_two_choose_two n
  have h' := int_two_choose_two q
  have hn' : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := Nat.cast_sub (by omega)
  have hq' : ((n-q : ℕ) : ℤ) = (n : ℤ)-(q : ℤ) := Nat.cast_sub (by omega)
  have he' : (q.choose 2 : ℤ) ≤ (e : ℤ) + (q : ℤ)*((n : ℤ)-(q : ℤ)) := by
    rw [← hq']
    exact_mod_cast he
  have hp : 0 ≤ ((n : ℤ)-(q : ℤ))*((n : ℤ)-1-(q : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have ht : (n.choose 2 : ℤ) ≤ (e : ℤ) +
      (((n-q : ℕ) : ℤ) * (2*(((n-1 : ℕ) : ℤ)))) := by
    rw [hn',hq']
    nlinarith only [h,h',he',hp]
  exact_mod_cast ht

theorem elementary_linear_budget (n q m E T c Δ : ℕ)
    (hq : q ≤ m) (hm : m ≤ n) (hn : 3 ≤ n) (hqn : q < n)
    (hB : E ≤ T + ((2*m-q).choose 2 - q.choose 2) + (m-q)*(n-2))
    (hT : T+c ≤ q*Δ) (hdef : n.choose 2 ≤ c + (n-q)*(2*(n-1)))
    (hD : 5*(n-1) ≤ Δ) :
    E+n.choose 2 ≤ n*Δ := by
  have hp := symmetric_choose_budget n q m hq hm (by omega)
  have hOut := Nat.mul_le_mul_right (n-2) (show m-q ≤ n-q by omega)
  let l := n-q
  have hs : q+l = n := by dsimp [l]; omega
  have hSplit : q*Δ+l*Δ = n*Δ := by rw [← Nat.add_mul,hs]
  have hsum : (2*n-1)+(n-2)+2*(n-1) = 5*(n-1) := by omega
  have heq := congrArg (l * ·) hsum
  simp only [Nat.mul_add] at heq
  have hdegree := Nat.mul_le_mul_left l hD
  change (2*m-q).choose 2 - q.choose 2 ≤ l*(2*n-1) at hp
  change (m-q)*(n-2) ≤ l*(n-2) at hOut
  change n.choose 2 ≤ c + l*(2*(n-1)) at hdef
  omega

/-- Both matching branches with a linear degree threshold, conditional
only on the published matching cap. This uses the elementary core
density bound, but not the sharper coupled contact count. -/
theorem sharp_elementary_linear_of_matching_cap [Fintype W] (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 3 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hD : 10*(k-1) ≤ Δ)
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
    have hB := nonheavy_edge_budget H M hM O (n-2) hbc A
      (by simpa only [← hZA] using hheavy) (by simpa only [← hZA] using hlight)
    have hsub : H.edgeFinset ⊆ G.edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | h a b =>
        intro he
        exact SimpleGraph.mem_edgeFinset.mpr (hHG (SimpleGraph.mem_edgeFinset.mp he))
    have hInc := selected_incidence_bound G H.edgeFinset I hsub Δ (fun a _ ↦ hd a)
    have hql : q < n := lt_of_le_of_ne (hq.trans hcap) hqN
    have hns : 3 ≤ n := by dsimp [n]; omega
    have hdef : n.choose 2 ≤ (insideEdges G.edgeFinset I).card + (n-q)*(2*(n-1)) := by
      by_cases hQ : k < q
      · have hbound := heavy_core_complement_edge_bound G H hHG hstrong I Z k hk
          (by omega) (by omega) hIZ hIheavy hno
        rw [hIC] at hbound
        change q.choose 2 ≤ (insideEdges G.edgeFinset I).card + q*(n-q) at hbound
        exact core_deficit_arithmetic n q _ hns hql hbound
      · have hs : (n-1) ≤ 2*(n-q) := by dsimp [n] at *; omega
        have hn' : n ≤ 2*(n-1) := by omega
        have hpos := Nat.mul_le_mul_left (n-1) hs
        have hpos' := Nat.mul_le_mul_left (n-1) hn'
        have hn'' : n.choose 2 ≤ (n-1)*(n-1) := by
          have hform := int_two_choose_two n
          have he : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := by
            rw [Nat.cast_sub (show 1 ≤ n by omega)]
            norm_num
          have hp : (n : ℤ) ≤ 2*((n : ℤ)-1) := by omega
          have h := mul_le_mul_of_nonneg_right hp (show 0 ≤ (n : ℤ)-1 by omega)
          have ht : (n.choose 2 : ℤ) ≤ ((n-1 : ℕ) : ℤ)*((n-1 : ℕ) : ℤ) := by
            rw [he]
            nlinarith only [hform,h]
          exact_mod_cast ht
        have he : (n-1)*(2*(n-q)) = (n-q)*(2*(n-1)) := by ring
        omega
    rw [hIC] at hInc
    apply elementary_linear_budget n q M.card _ _ _ Δ hq hcap hns hql hB hInc hdef
    dsimp [n]
    omega

#print axioms sharp_elementary_linear_of_matching_cap
end StrongCliqueWeighted
