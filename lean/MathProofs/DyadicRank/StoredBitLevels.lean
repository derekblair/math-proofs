import MathProofs.DyadicRank.StoredBitBatches

/-! All batches of the split tree, grouped by tree depth and merge depth.
At each pair of depths the shores are disjoint, so candidates sum to at
most the order and hits to at most the raw length. These are hypotheses
on the grouping; the bounds are per level and over all levels. -/
namespace DyadicRank.StoredBit

theorem squares_le (r : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a ≤ 2 * r) :
    (l.map (fun a => a ^ 2)).sum ≤ 2 * r * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ≤ 2 * r := hl a (List.mem_cons_self)
    have hl' : ∀ b ∈ l, b ≤ 2 * r := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have h1 : a ^ 2 ≤ 2 * r * a := by
      have h0 : a ^ 2 = a * a := Nat.pow_two a
      rw [h0]
      exact Nat.mul_le_mul_right a ha
    rw [List.map_cons, List.sum_cons]
    calc a ^ 2 + (l.map (fun a => a ^ 2)).sum ≤ 2 * r * a + 2 * r * l.sum :=
          Nat.add_le_add h1 (ih hl')
      _ = 2 * r * (a + l.sum) := by rw [Nat.mul_add]

theorem split_words (l : List (ℕ × ℕ)) :
    (l.map (fun p => 2 * p.2 + 2 * p.1 ^ 2 + 4 * p.1)).sum =
      2 * (l.map Prod.snd).sum + 2 * (l.map (fun p => p.1 ^ 2)).sum +
        4 * (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, ih]
    ring

theorem members (l : List (ℕ × ℕ)) {a : ℕ} (ha : a ∈ l.map Prod.fst) : ∃ p ∈ l, p.1 = a := by
  rw [List.mem_map] at ha
  exact ha

/-- Heap words of the batches at one pair of depths. -/
def levelWords (l : List (ℕ × ℕ)) : ℕ :=
  (l.map (fun p => 2 * p.2 + 2 * p.1 ^ 2 + 4 * p.1)).sum

theorem words_le (r n e : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 ≤ 2 * r)
    (hn : (l.map Prod.fst).sum ≤ n) (hm : (l.map Prod.snd).sum ≤ e) :
    levelWords l ≤ 2 * e + (4 * r + 4) * n := by
  have h1 : (l.map (fun p => p.1 ^ 2)).sum ≤ 2 * r * (l.map Prod.fst).sum := by
    refine squares_le r (l.map Prod.fst) ?_
    intro a ha
    obtain ⟨p, hp, hpa⟩ := members l ha
    rw [← hpa]
    exact hl p hp
  have h3 : 2 * (2 * r * (l.map Prod.fst).sum) ≤ 4 * r * n := by
    rw [show 2 * (2 * r * (l.map Prod.fst).sum) = 4 * r * (l.map Prod.fst).sum by ring]
    exact Nat.mul_le_mul_left _ hn
  have h4 : 4 * r * n + 4 * n = (4 * r + 4) * n := by ring
  unfold levelWords
  rw [split_words]
  omega

/-- Column-loop steps of the batches at one pair of depths. -/
def levelSteps (f : ℕ → ℕ → List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  ((f i j).map (fun p => 1 + p.1 * p.2 + p.1 ^ 3)).sum

theorem levelSteps_eq (f : ℕ → ℕ → List (ℕ × ℕ)) (i j : ℕ) :
    levelSteps f i j = ((f i j).map (fun p => 1 + p.1 * p.2 + p.1 ^ 3)).sum := rfl

/-- Both bounds over a grid of depths. -/
theorem grid_le (L₁ L₂ c : ℕ) (g : ℕ → ℕ → ℕ) (h : ∀ i < L₁, ∀ j < L₂, g i j ≤ c) :
    ((List.range L₁).map (fun i => ((List.range L₂).map (fun j => g i j)).sum)).sum ≤
      L₁ * L₂ * c := by
  have inner : ∀ i < L₁, ((List.range L₂).map (fun j => g i j)).sum ≤ L₂ * c :=
    fun i hi => levels_le L₂ c (fun j => g i j) (h i hi)
  exact (levels_le L₁ (L₂ * c)
    (fun i => ((List.range L₂).map (fun j => g i j)).sum) inner).trans_eq (by ring)

theorem steps_levels (L₁ L₂ r n e : ℕ) (f : ℕ → ℕ → List (ℕ × ℕ))
    (hl : ∀ i < L₁, ∀ j < L₂, ∀ p ∈ f i j, p.1 ≤ 2 * r)
    (hk : ∀ i < L₁, ∀ j < L₂, (f i j).length ≤ n)
    (hm : ∀ i < L₁, ∀ j < L₂, (f i j).map Prod.snd |>.sum ≤ e)
    (hn : ∀ i < L₁, ∀ j < L₂, (f i j).map Prod.fst |>.sum ≤ n) :
    ((List.range L₁).map (fun i => ((List.range L₂).map (fun j => levelSteps f i j)).sum)).sum ≤
      L₁ * L₂ * (n + 2 * r * e + (2 * r) ^ 2 * n) :=
  grid_le L₁ L₂ _ (fun i j => levelSteps f i j)
    (fun i hi j hj => (levelSteps_eq f i j).trans_le
      (batches_le r n e (f i j) (hl i hi j hj) (hk i hi j hj) (hm i hi j hj) (hn i hi j hj)))

theorem words_levels (L₁ L₂ r n e : ℕ) (f : ℕ → ℕ → List (ℕ × ℕ))
    (hl : ∀ i < L₁, ∀ j < L₂, ∀ p ∈ f i j, p.1 ≤ 2 * r)
    (hn : ∀ i < L₁, ∀ j < L₂, (f i j).map Prod.fst |>.sum ≤ n)
    (hm : ∀ i < L₁, ∀ j < L₂, (f i j).map Prod.snd |>.sum ≤ e) :
    ((List.range L₁).map (fun i => ((List.range L₂).map (fun j => levelWords (f i j))).sum)).sum ≤
      L₁ * L₂ * (2 * e + (4 * r + 4) * n) :=
  grid_le L₁ L₂ _ (fun i j => levelWords (f i j))
    (fun i hi j hj => words_le r n e (f i j) (hl i hi j hj) (hn i hi j hj) (hm i hi j hj))

/-- The Section 582 account of all batches in a tree of depth range H. -/
theorem words_square (H r n e : ℕ) (f : ℕ → ℕ → List (ℕ × ℕ))
    (hl : ∀ i < H, ∀ j < H, ∀ p ∈ f i j, p.1 ≤ 2 * r)
    (hn : ∀ i < H, ∀ j < H, (f i j).map Prod.fst |>.sum ≤ n)
    (hm : ∀ i < H, ∀ j < H, (f i j).map Prod.snd |>.sum ≤ e) :
    ((List.range H).map (fun i => ((List.range H).map (fun j => levelWords (f i j))).sum)).sum ≤
      H * H * (2 * e + (4 * r + 4) * n) :=
  words_levels H H r n e f hl hn hm

end DyadicRank.StoredBit
