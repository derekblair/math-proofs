import MathProofs.PosetSharedMiddle.Balance
import Mathlib.Order.Interval.Finset.Fin

/-!
# Expectations over linear extensions, heights, and pair balance

The notation follows Aires–Chan–Pak–Panova, *Breaking the infinite barrier in the 1/3–2/3
conjecture*, arXiv:2609.30888v2 (ACPP v2). There `f` is a uniformly random linear extension
with positions numbered from `1`. Here `L.1 x : Fin n` is numbered from `0`, so
`f(x) = L.1 x + 1`.

* `expect g` is the expectation of `g` under the uniform distribution on `LinExt α`, and
  `ind E` is the indicator of the event `E`, with `expect (ind E) = prob E`.
* `height x` is the height `h(x) := E[f(x)]` of ACPP v2, §2.1. It equals
  `1 + expBefore x` (`height_eq_one_add_expBefore`).
* `pairBalance x y` is `δ(P; x, y) := min(P[f(x) < f(y)], P[f(y) < f(x)])` of ACPP v2, §1.3.
-/

namespace PosetSharedMiddle

universe u

variable {α : Type u} [PartialOrder α] [Fintype α]

noncomputable instance : Fintype (LinExt α) := Fintype.ofFinite _

theorem card_linExt_pos_real : (0 : ℝ) < Nat.card (LinExt α) := by
  exact_mod_cast card_linExt_pos

/-- The expectation of `g` under the uniform distribution on linear extensions. -/
noncomputable def expect (g : LinExt α → ℝ) : ℝ :=
  (∑ L : LinExt α, g L) / (Nat.card (LinExt α) : ℝ)

theorem expect_add (g h : LinExt α → ℝ) :
    expect (fun L => g L + h L) = expect g + expect h := by
  unfold expect
  rw [Finset.sum_add_distrib, add_div]

theorem expect_sub (g h : LinExt α → ℝ) :
    expect (fun L => g L - h L) = expect g - expect h := by
  unfold expect
  rw [Finset.sum_sub_distrib, sub_div]

theorem expect_const (c : ℝ) : expect (fun _ : LinExt α => c) = c := by
  have hne : (Fintype.card (LinExt α) : ℝ) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_linExt_pos_real.ne'
  unfold expect
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card,
    mul_div_cancel_left₀ _ hne]

theorem expect_const_mul (c : ℝ) (g : LinExt α → ℝ) :
    expect (fun L => c * g L) = c * expect g := by
  unfold expect
  rw [← Finset.mul_sum, mul_div_assoc]

theorem expect_mono {g h : LinExt α → ℝ} (hgh : ∀ L, g L ≤ h L) : expect g ≤ expect h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun L _ => hgh L) card_linExt_pos_real.le

theorem expect_lt_expect {g h : LinExt α → ℝ} (hgh : ∀ L, g L ≤ h L) (L₀ : LinExt α)
    (h₀ : g L₀ < h L₀) : expect g < expect h :=
  div_lt_div_of_pos_right
    (Finset.sum_lt_sum (fun L _ => hgh L) ⟨L₀, Finset.mem_univ _, h₀⟩) card_linExt_pos_real

theorem expect_sum {ι : Type*} (s : Finset ι) (g : ι → LinExt α → ℝ) :
    expect (fun L => ∑ i ∈ s, g i L) = ∑ i ∈ s, expect (g i) := by
  unfold expect
  rw [Finset.sum_comm, Finset.sum_div]

/-- The indicator of an event, as a real-valued function. -/
noncomputable def ind (E : LinExt α → Prop) (L : LinExt α) : ℝ := by
  classical
  exact if E L then 1 else 0

theorem ind_of {E : LinExt α → Prop} {L : LinExt α} (h : E L) : ind E L = 1 := by
  unfold ind
  rw [ite_eq_left h]

theorem ind_of_not {E : LinExt α → Prop} {L : LinExt α} (h : ¬ E L) : ind E L = 0 := by
  unfold ind
  rw [ite_eq_right h]

theorem ind_nonneg (E : LinExt α → Prop) (L : LinExt α) : 0 ≤ ind E L := by
  by_cases h : E L
  · rw [ind_of h]
    exact zero_le_one
  · rw [ind_of_not h]

theorem ind_le_one (E : LinExt α → Prop) (L : LinExt α) : ind E L ≤ 1 := by
  by_cases h : E L
  · rw [ind_of h]
  · rw [ind_of_not h]
    exact zero_le_one

theorem expect_ind (E : LinExt α → Prop) : expect (ind E) = prob E := by
  classical
  unfold expect prob
  congr 1
  have hsum : ∑ L : LinExt α, ind E L =
      ∑ L : LinExt α, if E L then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun L _ => by
      by_cases h : E L
      · rw [ind_of h, ite_eq_left h]
      · rw [ind_of_not h, ite_eq_right h]
  rw [hsum, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Probabilities of disjoint events add. -/
theorem prob_or_of_disjoint {E E' : LinExt α → Prop} (h : ∀ L, ¬ (E L ∧ E' L)) :
    prob (fun L => E L ∨ E' L) = prob E + prob E' := by
  rw [← expect_ind, ← expect_ind E, ← expect_ind E', ← expect_add]
  congr 1
  funext L
  by_cases hE : E L
  · have hE' : ¬ E' L := fun hE' => h L ⟨hE, hE'⟩
    rw [ind_of (Or.inl hE), ind_of hE, ind_of_not hE', add_zero]
  · by_cases hE' : E' L
    · rw [ind_of (Or.inr hE'), ind_of_not hE, ind_of hE', zero_add]
    · rw [ind_of_not (fun h' => h'.elim hE hE'), ind_of_not hE, ind_of_not hE', add_zero]

theorem prob_congr {E E' : LinExt α → Prop} (h : ∀ L, E L ↔ E' L) : prob E = prob E' := by
  have : E = E' := funext fun L => propext (h L)
  rw [this]

/-- The union bound. -/
theorem prob_or_le (E E' : LinExt α → Prop) :
    prob (fun L => E L ∨ E' L) ≤ prob E + prob E' := by
  have h : prob (fun L => E L ∨ E' L) = prob E + prob (fun L => E' L ∧ ¬ E L) := by
    rw [← prob_or_of_disjoint (E := E) (E' := fun L => E' L ∧ ¬ E L) fun L h => h.2.2 h.1]
    exact prob_congr fun L => by tauto
  have := prob_mono (E := fun L => E' L ∧ ¬ E L) (E' := E') fun L h => h.1
  linarith

/-- The number of elements before `x` in `L` is the position `L.1 x`, numbered from `0`. -/
theorem card_before_eq (L : LinExt α) (x : α) [DecidablePred fun w => L.Before w x] :
    (Finset.univ.filter fun w => L.Before w x).card = (L.1 x : ℕ) := by
  classical
  have hmap : (Finset.univ.filter fun w => L.Before w x).map L.1.toEmbedding =
      Finset.Iio (L.1 x) := by
    ext i
    rw [Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2
    · intro hi
      refine ⟨L.1.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      show L.1 (L.1.symm i) < L.1 x
      simpa using hi
  rw [← Finset.card_map, hmap, Fin.card_Iio]

/-- The position `L.1 x` as a sum of indicators: `f(x) - 1 = #{w : f(w) < f(x)}`. -/
theorem pos_eq_sum_ind (L : LinExt α) (x : α) :
    ((L.1 x : ℕ) : ℝ) = ∑ w : α, ind (fun L : LinExt α => L.Before w x) L := by
  classical
  rw [← card_before_eq L x]
  have hsum : ∑ w : α, ind (fun L : LinExt α => L.Before w x) L =
      ∑ w : α, if L.Before w x then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun w _ => by
      by_cases h : L.Before w x
      · rw [ind_of (E := fun L : LinExt α => L.Before w x) h, ite_eq_left h]
      · rw [ind_of_not (E := fun L : LinExt α => L.Before w x) h, ite_eq_right h]
  rw [hsum, Finset.sum_boole]

/-- ACPP v2, §2.1: the height `h(x) := E[f(x)]`, with positions numbered from `1`. -/
noncomputable def height (x : α) : ℝ :=
  expect fun L : LinExt α => ((L.1 x : ℕ) : ℝ) + 1

theorem height_eq_one_add_expBefore (x : α) : height x = 1 + expBefore x := by
  unfold height
  rw [expect_add, expect_const, add_comm]
  congr 1
  have hfun : (fun L : LinExt α => ((L.1 x : ℕ) : ℝ)) =
      fun L => ∑ w : α, ind (fun L : LinExt α => L.Before w x) L :=
    funext fun L => pos_eq_sum_ind L x
  rw [hfun, expect_sum]
  unfold expBefore
  exact Finset.sum_congr rfl fun w _ => expect_ind _

theorem val_lt_of_before {L : LinExt α} {x y : α} (h : L.Before x y) :
    (L.1 x : ℕ) < (L.1 y : ℕ) :=
  h

theorem height_lt_of_lt {x y : α} (h : x < y) : height x < height y := by
  obtain ⟨L₀⟩ := linExt_nonempty (α := α)
  unfold height
  refine expect_lt_expect (fun L => ?_) L₀ ?_
  · have := val_lt_of_before (L.before_of_lt h)
    have : ((L.1 x : ℕ) : ℝ) < (L.1 y : ℕ) := by exact_mod_cast this
    linarith
  · have := val_lt_of_before (L₀.before_of_lt h)
    have : ((L₀.1 x : ℕ) : ℝ) < (L₀.1 y : ℕ) := by exact_mod_cast this
    linarith

theorem one_le_height (x : α) : 1 ≤ height x := by
  have h := expect_mono (α := α) (g := fun _ => (1 : ℝ))
    (h := fun L : LinExt α => ((L.1 x : ℕ) : ℝ) + 1) (fun L => by
      have : (0 : ℝ) ≤ (L.1 x : ℕ) := Nat.cast_nonneg _
      linarith)
  rwa [expect_const] at h

theorem height_le_card (x : α) : height x ≤ Fintype.card α := by
  have h := expect_mono (α := α) (g := fun L : LinExt α => ((L.1 x : ℕ) : ℝ) + 1)
    (h := fun _ => (Fintype.card α : ℝ)) (fun L => by
      have : (L.1 x : ℕ) + 1 ≤ Fintype.card α := (L.1 x).isLt
      exact_mod_cast this)
  rwa [expect_const] at h

/-- Two distinct elements occupy distinct positions, so `h(x) + h(y) ≥ 1 + 2`. -/
theorem three_le_height_add {x y : α} (hxy : x ≠ y) : 3 ≤ height x + height y := by
  unfold height
  rw [← expect_add]
  have h := expect_mono (α := α) (g := fun _ => (3 : ℝ))
    (h := fun L : LinExt α => (((L.1 x : ℕ) : ℝ) + 1) + (((L.1 y : ℕ) : ℝ) + 1)) (fun L => by
      have hne : (L.1 x : ℕ) ≠ (L.1 y : ℕ) := fun e =>
        hxy (L.1.injective (Fin.ext e))
      have : 1 ≤ (L.1 x : ℕ) + (L.1 y : ℕ) := by omega
      have : (1 : ℝ) ≤ ((L.1 x : ℕ) : ℝ) + (L.1 y : ℕ) := by exact_mod_cast this
      linarith)
  rwa [expect_const] at h

/-- Two distinct elements occupy distinct positions in `[n]`, so `h(x) + h(y) ≤ n + (n - 1)`. -/
theorem height_add_le {x y : α} (hxy : x ≠ y) :
    height x + height y ≤ 2 * (Fintype.card α : ℝ) - 1 := by
  unfold height
  rw [← expect_add]
  have h := expect_mono (α := α)
    (g := fun L : LinExt α => (((L.1 x : ℕ) : ℝ) + 1) + (((L.1 y : ℕ) : ℝ) + 1))
    (h := fun _ => 2 * (Fintype.card α : ℝ) - 1) (fun L => by
      have hne : (L.1 x : ℕ) ≠ (L.1 y : ℕ) := fun e =>
        hxy (L.1.injective (Fin.ext e))
      have hx : (L.1 x : ℕ) < Fintype.card α := (L.1 x).isLt
      have hy : (L.1 y : ℕ) < Fintype.card α := (L.1 y).isLt
      have : (L.1 x : ℕ) + (L.1 y : ℕ) + 3 ≤ 2 * Fintype.card α := by omega
      have : ((L.1 x : ℕ) : ℝ) + (L.1 y : ℕ) + 3 ≤ 2 * (Fintype.card α : ℝ) := by
        exact_mod_cast this
      linarith)
  rwa [expect_const] at h

theorem height_sub (x y : α) :
    height y - height x = expect fun L : LinExt α => ((L.1 y : ℕ) : ℝ) - (L.1 x : ℕ) := by
  unfold height
  rw [← expect_sub]
  congr 1
  funext L
  ring

/-- ACPP v2, §1.3: `δ(P; x, y) := min(P[f(x) < f(y)], P[f(y) < f(x)])`. -/
noncomputable def pairBalance (x y : α) : ℝ :=
  min (prob fun L : LinExt α => L.Before x y) (prob fun L : LinExt α => L.Before y x)

theorem pairBalance_comm (x y : α) : pairBalance x y = pairBalance y x :=
  min_comm _ _

theorem pairBalance_le_balance {x y : α} (h : x ≠ y) : pairBalance x y ≤ balance α :=
  le_balance h

/-- `δ(P) = max_{x ≠ y} δ(P; x, y)`: the maximum is attained. -/
theorem exists_pairBalance_eq_balance (hn : ∃ x y : α, x ≠ y) :
    ∃ x y : α, x ≠ y ∧ pairBalance x y = balance α := by
  obtain ⟨x₀, y₀, h₀⟩ := hn
  have : Nonempty {p : α × α // p.1 ≠ p.2} := ⟨⟨(x₀, y₀), h₀⟩⟩
  obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : {p : α × α // p.1 ≠ p.2} =>
    min (prob fun L : LinExt α => L.Before p.1.1 p.1.2)
      (prob fun L : LinExt α => L.Before p.1.2 p.1.1))
  exact ⟨p.1.1, p.1.2, p.2, hp⟩

end PosetSharedMiddle
