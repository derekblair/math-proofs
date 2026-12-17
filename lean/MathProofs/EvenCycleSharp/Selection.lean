import MathProofs.EvenCycleSharp.Main

/-! The same theorem with the selected edges given as a subgraph `H` of the host
`G`. Here `H` is a strong selection when any two vertex-disjoint edges of `H` have
an endpoint of one adjacent in `G` to an endpoint of the other. The bound is
written additively as `|E(H)| + binom(2k - 1, 2) ≤ (2k - 1)Δ`. -/
namespace EvenCycleSharp
open SimpleGraph

section
variable {W : Type*}

/-- Vertex-disjoint selected edges are joined by an edge of the host. -/
def StrongSelection (G H : SimpleGraph W) : Prop :=
  ∀ {a x b y : W}, H.Adj a x → H.Adj b y →
    a ≠ b → a ≠ y → x ≠ b → x ≠ y →
    G.Adj a b ∨ G.Adj a y ∨ G.Adj x b ∨ G.Adj x y

/-- The edge set of a strong selection is a strong clique of the host. -/
theorem strong_of_selection {G H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    (hS : StrongSelection G H) : Strong G H.edgeFinset := by
  intro a b c d he hf
  have hab : H.Adj a b := mem_edgeFinset.mp he
  have hcd : H.Adj c d := mem_edgeFinset.mp hf
  by_cases h1 : a = c
  · exact Or.inl h1
  by_cases h2 : a = d
  · exact Or.inr (Or.inl h2)
  by_cases h3 : b = c
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : b = d
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (hS hab hcd h1 h2 h3 h4))))

/-- The upper bound for a strong selection, from the general threshold. -/
theorem upper_selection [Fintype W] (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    {k Δ : ℕ} (hk : 3 ≤ k) (lo : KGLow.threshR1 k ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2 * k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card + (2 * k - 1).choose 2 ≤ (2 * k - 1) * Δ := by
  have four := KGLow.four_mul_sub_two_le_threshR1 hk
  have bound := upper hk lo hd hno (edgeFinset_mono hHG) (strong_of_selection hS)
  rw [← value_add (k := k) (Δ := Δ) (by omega) (by omega)]
  omega

/-- The hairy complete graph as a strong selection of itself. -/
theorem selection_hairy (n r : ℕ) : StrongSelection (Hairy.graph n r) (Hairy.graph n r) := by
  intro a x b y h j h₁ h₂ h₃ h₄
  rcases Hairy.strong n r a x b y h j with he | he | he | he | he
  · exact (h₁ he).elim
  · exact (h₂ he).elim
  · exact (h₃ he).elim
  · exact (h₄ he).elim
  · exact he

/-- The attaining graph in additive form, with `n` core vertices and `r` leaves at each. -/
theorem hairy_selection_facts (k Δ n r : ℕ) (hk : 2 ≤ k) (hΔ : 2 * k - 2 ≤ Δ)
    (hn : n = 2 * k - 1) (hr : r = Δ - (n - 1)) :
    (∀ v, (Hairy.graph n r).degree v ≤ Δ) ∧
      StrongSelection (Hairy.graph n r) (Hairy.graph n r) ∧
      (¬ ∃ x : Hairy.V n r, ∃ p : (Hairy.graph n r).Walk x x, p.IsCycle ∧ p.length = 2 * k) ∧
      (Hairy.graph n r).edgeFinset.card + n.choose 2 = n * Δ := by
  refine ⟨fun v => (Hairy.degree_le n r v).trans (by omega), selection_hairy n r,
    Hairy.cycle_free n r (2 * k) (by omega), ?_⟩
  have h := Hairy.two_mul_edge_count n r
  rw [show n - 1 + r = Δ by omega] at h
  have hc := Nat.choose_two_right n
  rw [show n * (n - 1) = 2 * (n * (k - 1)) by rw [show n - 1 = 2 * (k - 1) by omega]; ring,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at hc
  have hnr : n * r + 2 * (n * (k - 1)) = n * Δ := by
    rw [show 2 * (n * (k - 1)) = n * (2 * (k - 1)) by ring, ← Nat.mul_add,
      show r + 2 * (k - 1) = Δ by omega]
  rw [hc]
  omega

/-- The attaining graph in additive form: `|E| + binom(n, 2) = nΔ` with `n = 2k - 1`
core vertices and `Δ - (n - 1)` leaves at each. -/
theorem attaining_graph (k Δ : ℕ) (hk : 2 ≤ k) (hΔ : 2 * k - 2 ≤ Δ) :
    let n := 2 * k - 1
    let r := Δ - (n - 1)
    let G := Hairy.graph n r
    (∀ v, G.degree v ≤ Δ) ∧ StrongSelection G G ∧
      (¬ ∃ x : Hairy.V n r, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2 * k) ∧
      G.edgeFinset.card + n.choose 2 = n * Δ :=
  hairy_selection_facts k Δ _ _ hk hΔ rfl rfl

end

variable {W : Type*} [Fintype W]

/-- The bound at `Δ ≥ 7(k - 1) - max(1, ⌊(k - 1)/100⌋)` for `k ≥ 4`, in the selection form. -/
theorem strong_clique_upper_hundred (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (k Δ : ℕ) (hk : 4 ≤ k) (hD : 7*(k-1)-max 1 ((k-1)/100) ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card+(2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  refine upper_selection G H hHG hS (by omega) ((threshold_le_six (by omega)).trans ?_) hno hd
  rcases le_total ((k - 1) / 100) 1 with h | h
  · rw [max_eq_left h] at hD; omega
  · rw [max_eq_right h] at hD; omega

/-- An attaining graph in the same range. -/
theorem strong_clique_attainment_hundred (k Δ : ℕ) (hk : 4 ≤ k)
    (hD : 7*(k-1)-max 1 ((k-1)/100) ≤ Δ) :
    let n := 2*k-1
    let r := Δ-(n-1)
    let G := Hairy.graph n r
    (∀ v, G.degree v ≤ Δ) ∧ StrongSelection G G ∧
      (¬ ∃ x : Hairy.V n r, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) ∧
      G.edgeFinset.card+n.choose 2 = n*Δ := by
  apply attaining_graph k Δ (by omega)
  rcases le_total ((k - 1) / 100) 1 with h | h
  · rw [max_eq_left h] at hD; omega
  · rw [max_eq_right h] at hD; omega

/-- The bound at `Δ ≥ 7K - ⌊K/56⌋ + 1` with `K = k - 1 ≥ 200`, in the selection form. -/
theorem strong_clique_upper_fifty_six (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (k Δ : ℕ) (hk : 201 ≤ k) (hD : 7*(k-1)-(k-1)/56+1 ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card+(2*k-1).choose 2 ≤ (2*k-1)*Δ :=
  upper_selection G H hHG hS (by omega) ((threshold_le_six (by omega)).trans (by omega)) hno hd

/-- An attaining graph in the same range. -/
theorem strong_clique_attainment_fifty_six (k Δ : ℕ) (hk : 201 ≤ k)
    (hD : 7*(k-1)-(k-1)/56+1 ≤ Δ) :
    let n := 2*k-1
    let r := Δ-(n-1)
    let G := Hairy.graph n r
    (∀ v, G.degree v ≤ Δ) ∧ StrongSelection G G ∧
      (¬ ∃ x : Hairy.V n r, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) ∧
      G.edgeFinset.card+n.choose 2 = n*Δ :=
  attaining_graph k Δ (by omega) (by omega)

end EvenCycleSharp
