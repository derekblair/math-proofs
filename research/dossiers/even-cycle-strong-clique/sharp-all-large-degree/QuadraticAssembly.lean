import NonHeavyEdgeBudget

namespace StrongCliqueWeighted

variable {W : Type*} [DecidableEq W]

theorem int_two_choose_two (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    change 2 * ((n.choose 1 + n.choose 2 : ℕ) : ℤ) =
      ((↑n : ℤ)+1) * ((↑n : ℤ)+1-1)
    rw [Nat.choose_one_right, Nat.cast_add]
    nlinarith

theorem symmetric_choose_budget (n q m : ℕ) (hq : q ≤ m) (hm : m ≤ n)
    (hn : 2 ≤ n) :
    (2*m-q).choose 2 - q.choose 2 ≤ (n-q)*(2*n-1) := by
  have ht := Nat.choose_le_choose 2 (show 2*m-q ≤ 2*n-q by omega)
  have hi := int_two_choose_two (2*n-q)
  have hq' := int_two_choose_two q
  have hval : ((2*n-q : ℕ) : ℤ) = 2*(n : ℤ)-(q : ℤ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hval] at hi
  have h : ((2*n-q).choose 2 : ℤ) ≤
      (q.choose 2 : ℤ) + ((n : ℤ)-(q : ℤ))*(2*(n : ℤ)-1) := by
    nlinarith only [hi,hq']
  have hl : ((n-q : ℕ) : ℤ) = (n : ℤ)-(q : ℤ) := Nat.cast_sub (hq.trans hm)
  have hr : ((2*n-1 : ℕ) : ℤ) = 2*(n : ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← hl,← hr] at h
  have hh : (2*n-q).choose 2 ≤ q.choose 2+(n-q)*(2*n-1) := by exact_mod_cast h
  omega

theorem omitted_count_arithmetic (n q m E T Δ : ℕ)
    (hq : q ≤ m) (hm : m ≤ n) (hn : 3 ≤ n) (hqn : q < n)
    (hB : E ≤ T + ((2*m-q).choose 2 - q.choose 2) + (m-q)*(n-2))
    (hT : T ≤ q*Δ) (hD : n.choose 2 + (3*n-3) ≤ Δ) :
    E+n.choose 2 ≤ n*Δ := by
  have hp := symmetric_choose_budget n q m hq hm (by omega)
  have hOut := Nat.mul_le_mul_right (n-2) (show m-q ≤ n-q by omega)
  let l := n-q
  have hln : q+l = n := by dsimp [l]; omega
  have hl : 1 ≤ l := by dsimp [l]; omega
  have hadd : (2*n-1)+(n-2) = 3*n-3 := by omega
  have hmul := congrArg (l * ·) hadd
  rw [Nat.mul_add] at hmul
  have hp' : (2*m-q).choose 2 - q.choose 2 ≤ l*(2*n-1) := hp
  have hOut' : (m-q)*(n-2) ≤ l*(n-2) := hOut
  have hdegree := Nat.mul_le_mul_left l hD
  rw [Nat.mul_add] at hdegree
  have hchoose : n.choose 2 ≤ l*n.choose 2 := by simpa using Nat.mul_le_mul_right (n.choose 2) hl
  have hSplit : q*Δ+l*Δ = n*Δ := by rw [← Nat.add_mul,hln]
  omega

noncomputable def freeVertices [Fintype W] (M : Finset (Sym2 W)) : Finset W := by
  classical
  exact Finset.univ.filter (FreeOf M)

@[simp] theorem mem_freeVertices [Fintype W] (M : Finset (Sym2 W)) (x : W) :
    x ∈ freeVertices M ↔ FreeOf M x := by
  classical
  simp [freeVertices]

theorem freeVertices_eq_sdiff [Fintype W] (M : Finset (Sym2 W)) (O : MatchingOrientation M) :
    freeVertices M = (Finset.univ : Finset W) \ matchedVertices M O := by
  ext x
  simp only [mem_freeVertices, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hx hm
    obtain ⟨e,he,he'⟩ := (mem_matchedVertices_iff M O x).mp hm
    exact hx e he he'
  · exact free_if_not_matched O

/-- Both matching branches, with only the published global cap on a
maximum matching left as a graph-theoretic input. This first assembly
uses the quadratic cutoff; the paper's linear cutoff is separate. -/
theorem sharp_quadratic_of_matching_cap [Fintype W] (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 3 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hD : (2*k-1).choose 2 + (3*(2*k-1)-3) ≤ Δ)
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
    have hT : (hitEdges H.edgeFinset I).card ≤ q*Δ := by
      rw [hIC] at hInc
      omega
    exact omitted_count_arithmetic n q M.card _ _ Δ hq hcap (by dsimp [n]; omega)
      (lt_of_le_of_ne (hq.trans hcap) hqN) hB hT hD

#print axioms sharp_quadratic_of_matching_cap

end StrongCliqueWeighted
