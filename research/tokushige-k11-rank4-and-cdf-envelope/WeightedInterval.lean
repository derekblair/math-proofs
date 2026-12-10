namespace WeightedNatLaw

/-- Lower-tail mass strictly below the interval's left endpoint. -/
def lower (a : Nat) (l : Law) : Nat :=
  expect (fun x => if x < a then 1 else 0) l

/-- Bad mass for the closed interval [a,b]. -/
def outside (a b : Nat) (l : Law) : Nat :=
  expect (fun x => if x < a ∨ b < x then 1 else 0) l

theorem expect_add (l : Law) (f g : Nat → Nat) :
    expect (fun x => f x + g x) l = expect f l + expect g l := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨x,w⟩
    simp only [expect, Nat.mul_add, ih]
    ac_rfl

theorem lower_add_tail (a : Nat) (l : Law) : lower a l + tail a l = mass l := by
  unfold lower tail mass
  rw [← expect_add]
  have h : (fun x : Nat => (if x < a then 1 else 0) + (if a ≤ x then 1 else 0)) =
      (fun _ : Nat => 1) := by
    funext x
    by_cases hx : x < a
    · have hn : ¬ a ≤ x := by omega
      simp [hx, hn]
    · have hn : a ≤ x := by omega
      simp [hx, hn]
  rw [h]

theorem lower_antitone (a : Nat) (lo hi : Law) (h : Dominates lo hi) :
    lower a hi ≤ lower a lo := by
  have hlo := lower_add_tail a lo
  have hhi := lower_add_tail a hi
  have ht := h.2 a
  have hm := h.1
  omega

theorem outside_eq_lower_add_upper (a b : Nat) (hab : a ≤ b) (l : Law) :
    outside a b l = lower a l + tail (b+1) l := by
  unfold outside lower tail
  rw [← expect_add]
  have h : (fun x : Nat => if x < a ∨ b < x then 1 else 0) =
      (fun x : Nat => (if x < a then 1 else 0) + (if b+1 ≤ x then 1 else 0)) := by
    funext x
    by_cases hx : x < a
    · have hy : ¬ b+1 ≤ x := by omega
      simp [hx, hy]
    · by_cases hy : b < x
      · have hz : b+1 ≤ x := by omega
        simp [hx, hy, hz]
      · have hz : ¬ b+1 ≤ x := by omega
        simp [hx, hy, hz]
  rw [h]

theorem outside_bound (a b : Nat) (hab : a ≤ b) (lo real hi : Law)
    (hl : Dominates lo real) (hh : Dominates real hi) :
    outside a b real ≤ lower a lo + tail (b+1) hi := by
  rw [outside_eq_lower_add_upper a b hab]
  exact Nat.add_le_add (lower_antitone _ _ _ hl) (hh.2 (b+1))

def convThree (a b c : Law) : Law := conv (conv a b) c

theorem convThree_dominates (a b c d e f : Law)
    (had : Dominates a d) (hbe : Dominates b e) (hcf : Dominates c f) :
    Dominates (convThree a b c) (convThree d e f) :=
  conv_dominates _ _ _ _ (conv_dominates _ _ _ _ had hbe) hcf

theorem outside_three_bound (a b : Nat) (hab : a ≤ b)
    (lo₁ lo₂ lo₃ real₁ real₂ real₃ hi₁ hi₂ hi₃ : Law)
    (hl₁ : Dominates lo₁ real₁) (hl₂ : Dominates lo₂ real₂) (hl₃ : Dominates lo₃ real₃)
    (hh₁ : Dominates real₁ hi₁) (hh₂ : Dominates real₂ hi₂) (hh₃ : Dominates real₃ hi₃) :
    outside a b (convThree real₁ real₂ real₃) ≤
      lower a (convThree lo₁ lo₂ lo₃) + tail (b+1) (convThree hi₁ hi₂ hi₃) :=
  outside_bound a b hab _ _ _
    (convThree_dominates _ _ _ _ _ _ hl₁ hl₂ hl₃)
    (convThree_dominates _ _ _ _ _ _ hh₁ hh₂ hh₃)

/-- Map the score of every sample, preserving its multiplicity. -/
def scoreLaw (s : Nat → Nat) (l : Law) : Law :=
  l.map (fun x => (s x.1, x.2))

theorem expect_scoreLaw (s f : Nat → Nat) (l : Law) :
    expect f (scoreLaw s l) = expect (fun x => f (s x)) l := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨x,w⟩
    simp [scoreLaw, expect, ← ih]

/-- Three hue scores may be dependent; their marginal outside masses already suffice. -/
theorem outside_union_three_le (l : Law) (s₁ s₂ s₃ : Nat → Nat)
    (a₁ b₁ a₂ b₂ a₃ b₃ : Nat) :
    expect (fun x => if (s₁ x < a₁ ∨ b₁ < s₁ x) ∨
                         (s₂ x < a₂ ∨ b₂ < s₂ x) ∨
                         (s₃ x < a₃ ∨ b₃ < s₃ x) then 1 else 0) l ≤
      outside a₁ b₁ (scoreLaw s₁ l) + outside a₂ b₂ (scoreLaw s₂ l) +
        outside a₃ b₃ (scoreLaw s₃ l) := by
  unfold outside
  rw [expect_scoreLaw, expect_scoreLaw, expect_scoreLaw, ← expect_add, ← expect_add]
  apply expect_pointwise
  intro x
  by_cases h₁ : s₁ x < a₁ ∨ b₁ < s₁ x
  · simp [h₁] <;> omega
  · by_cases h₂ : s₂ x < a₂ ∨ b₂ < s₂ x
    · simp [h₁, h₂]
    · simp [h₁, h₂]

/-- Every hue marginal is a three-row independent sum. No independence across hues is assumed. -/
theorem outside_hues_bound (l : Law) (score : Fin 3 → Nat → Nat)
    (a b : Fin 3 → Nat) (hab : ∀ i, a i ≤ b i)
    (lo real hi : Fin 3 → Fin 3 → Law)
    (hl : ∀ i j, Dominates (lo i j) (real i j))
    (hh : ∀ i j, Dominates (real i j) (hi i j))
    (hm : ∀ i, scoreLaw (score i) l = convThree (real i 0) (real i 1) (real i 2)) :
    let allowance := fun i : Fin 3 =>
      lower (a i) (convThree (lo i 0) (lo i 1) (lo i 2)) +
        tail (b i+1) (convThree (hi i 0) (hi i 1) (hi i 2))
    expect (fun x => if (score 0 x < a 0 ∨ b 0 < score 0 x) ∨
                        (score 1 x < a 1 ∨ b 1 < score 1 x) ∨
                        (score 2 x < a 2 ∨ b 2 < score 2 x) then 1 else 0) l ≤
      allowance 0 + allowance 1 + allowance 2 := by
  dsimp only
  apply Nat.le_trans (outside_union_three_le l (score 0) (score 1) (score 2) _ _ _ _ _ _)
  have hb (i : Fin 3) :=
    outside_three_bound (a i) (b i) (hab i)
      (lo i 0) (lo i 1) (lo i 2) (real i 0) (real i 1) (real i 2)
      (hi i 0) (hi i 1) (hi i 2) (hl i 0) (hl i 1) (hl i 2) (hh i 0) (hh i 1) (hh i 2)
  rw [hm 0, hm 1, hm 2]
  exact Nat.add_le_add (Nat.add_le_add (hb 0) (hb 1)) (hb 2)

#print axioms outside_hues_bound
#print axioms lower_antitone
#print axioms outside_three_bound
#print axioms outside_union_three_le
end WeightedNatLaw
