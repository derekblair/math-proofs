module

public import K4D9U3.PathSpec

/-!
K4D9U3.Bits — bit-level lemmas for the soundness of wcheck (LEAN_PLAN rev 16, item S6; K4D9U3 copy by nu3/mknu.py; native, Neon review pending).
Core Lean only: clearing a set bit, OR-folds, popc as a filter length, submasks, and existence of a minimal cover inside
any cover (the "minimal admissible S" of R2).
-/

@[expose] public section
namespace K4D9U3
open K4D9C3

theorem testBit_two_mul_add_one (c k : Nat) : (2 * c + 1).testBit k = ((2 * c).testBit k || decide (k = 0)) := by
  have h := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) c
  simp only [Nat.pow_one] at h
  rw [h, Nat.testBit_or]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.testBit_lt_two_pow (x := 1) (i := k + 1) (Nat.one_lt_two_pow (by omega))]; simp

theorem testBit_two_mul (c k : Nat) : (2 * c).testBit k = (decide (1 ≤ k) && c.testBit (k - 1)) := by
  rw [show 2 * c = c * 2 ^ 1 by omega, Nat.testBit_mul_two_pow]

/-- clearing a set bit -/
theorem testBit_sub_two_pow (T i j : Nat) (h : T.testBit i = true) :
    (T - 2 ^ i).testBit j = (T.testBit j && decide (j ≠ i)) := by
  have hd := Nat.div_add_mod T (2 ^ i)
  have hr := Nat.mod_lt T (Nat.two_pow_pos i)
  have hodd : (T / 2 ^ i) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h; simpa using h
  obtain ⟨c, hc⟩ : ∃ c, T / 2 ^ i = 2 * c + 1 := ⟨T / 2 ^ i / 2, by omega⟩
  have e1 : T = 2 ^ i * (2 * c + 1) ||| T % 2 ^ i := by
    rw [← Nat.two_pow_add_eq_or_of_lt hr, ← hc]; omega
  have e2 : T - 2 ^ i = 2 ^ i * (2 * c) ||| T % 2 ^ i := by
    rw [← Nat.two_pow_add_eq_or_of_lt hr]
    have : 2 ^ i * (2 * c + 1) = 2 ^ i * (2 * c) + 2 ^ i := by rw [Nat.mul_add, Nat.mul_one]
    rw [← hc] at this; omega
  rw [e2]
  conv => rhs; rw [e1]
  simp only [Nat.testBit_or]
  rw [Nat.mul_comm (2 ^ i), Nat.mul_comm (2 ^ i), Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    testBit_two_mul_add_one, testBit_two_mul]
  by_cases hji : j < i
  · simp [show ¬ i ≤ j by omega, show j ≠ i by omega]
  · have hlt : T % 2 ^ i < 2 ^ j := Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]
    by_cases hj : j = i
    · subst hj; simp
    · simp [show i ≤ j by omega, hj, show j - i ≠ 0 by omega, show 1 ≤ j - i by omega]

theorem mem_sub_two_pow {T i j : Nat} (h : mem T i = true) : mem (T - 2 ^ i) j = (mem T j && decide (j ≠ i)) := by
  rw [mem_iff_testBit] at h ⊢; rw [testBit_sub_two_pow T i j h, mem_iff_testBit]

/-- OR-fold: a set bit of the result comes from the initial value or from some contributed term -/
theorem foldl_bit {α : Type} (step : Nat → α → Nat) (R : α → Nat → Prop)
    (hstep : ∀ acc x a, mem (step acc x) a = true → mem acc a = true ∨ R x a) :
    ∀ (l : List α) (init a : Nat), mem (l.foldl step init) a = true → mem init a = true ∨ ∃ x ∈ l, R x a := by
  intro l
  induction l with
  | nil => intro init a h; exact Or.inl h
  | cons x l ih =>
    intro init a h
    rcases ih (step init x) a h with h1 | ⟨y, hy, hR⟩
    · rcases hstep init x a h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨x, List.mem_cons_self .., h2⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hR⟩

theorem mem_or (x y a : Nat) : mem (x ||| y) a = (mem x a || mem y a) := by
  simp only [mem_iff_testBit, Nat.testBit_or]

/-- bmask bits -/
theorem bmask_bit (c : Ctx) (asg : List (Nat × Nat)) (u a : Nat) (h : mem (c.bmask asg u) a = true) :
    ∃ b < c.q, ∃ v < 3, mem (lookup asg b) v = true ∧ mem (((c.r2bad.getD u []).getD b []).getD v 0) a = true := by
  unfold Ctx.bmask at h
  have inner : ∀ (acc b a : Nat), mem ((List.range 3).foldl (fun acc2 v => if mem (lookup asg b) v then
      acc2 ||| ((((c.r2bad.getD u []).getD b []).getD v 0)) else acc2) acc) a = true →
      mem acc a = true ∨ ∃ v ∈ List.range 3, mem (lookup asg b) v = true ∧
        mem (((c.r2bad.getD u []).getD b []).getD v 0) a = true := by
    intro acc b a h
    refine foldl_bit _ (fun v a => mem (lookup asg b) v = true ∧
      mem (((c.r2bad.getD u []).getD b []).getD v 0) a = true) ?_ _ acc a h
    intro acc2 v a h2
    split at h2
    · rename_i hv
      rw [mem_or] at h2
      rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨hv, h3⟩
    · exact Or.inl h2
  rcases foldl_bit _ (fun b a => ∃ v ∈ List.range 3, mem (lookup asg b) v = true ∧
      mem (((c.r2bad.getD u []).getD b []).getD v 0) a = true) (fun acc b a h => inner acc b a h) _ 0 a h with
    h0 | ⟨b, hb, v, hv, h1, h2⟩
  · rw [mem_iff_testBit] at h0; simp at h0
  · exact ⟨b, List.mem_range.1 hb, v, List.mem_range.1 hv, h1, h2⟩

/-- popc as a filter length -/
theorem popc_eq (S : Nat) : ∀ n, popc n S = ((List.range n).filter fun i => mem S i).length := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [popc, ih, List.range_succ, List.filter_append, List.length_append]
    cases h : mem S n <;> simp [h]

/-- T is a submask of S -/
def Sub (T S : Nat) : Prop := ∀ i, mem T i = true → mem S i = true

theorem popc_mono {T S : Nat} (h : Sub T S) : ∀ n, popc n T ≤ popc n S := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [popc]
    cases hT : mem T n
    · cases mem S n <;> simp <;> omega
    · rw [h n hT]; simp; omega

theorem lt_two_pow_of_bits (T q : Nat) (h : ∀ i, mem T i = true → i < q) : T < 2 ^ q := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases hb : T.testBit i
  · rfl
  · have := h i (by rw [mem_iff_testBit]; exact hb); omega

/-- a cover contains a minimal cover (removing any one bit breaks it) -/
theorem minimal_sub (cov : Nat → Bool) : ∀ S, cov S = true →
    ∃ T, Sub T S ∧ T ≤ S ∧ cov T = true ∧ ∀ i, mem T i = true → cov (T - 2 ^ i) = false := by
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro hS
    by_cases hex : ∃ i, mem S i = true ∧ cov (S - 2 ^ i) = true
    · obtain ⟨i, hi, hc⟩ := hex
      have hle : 2 ^ i ≤ S := by
        apply Decidable.byContradiction; intro hlt
        rw [mem_iff_testBit, Nat.testBit_lt_two_pow (by omega)] at hi; exact absurd hi (by decide)
      have hpos := Nat.two_pow_pos i
      obtain ⟨T, hT, hTle, hcT, hmin⟩ := ih (S - 2 ^ i) (by omega) hc
      refine ⟨T, fun j hj => ?_, by omega, hcT, hmin⟩
      have := hT j hj
      rw [mem_sub_two_pow hi] at this
      simp only [Bool.and_eq_true] at this; exact this.1
    · refine ⟨S, fun j hj => hj, Nat.le_refl _, hS, fun i hi => ?_⟩
      cases hc : cov (S - 2 ^ i)
      · rfl
      · exact absurd ⟨i, hi, hc⟩ hex

end K4D9U3
end
