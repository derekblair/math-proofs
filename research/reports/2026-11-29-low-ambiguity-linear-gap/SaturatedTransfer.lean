import Mathlib.Tactic

namespace SaturatedTransfer

def clip (B x : Nat) : Nat := min B x

theorem clip_add (B x y : Nat) :
    clip B (x+y) = clip B (clip B x + clip B y) := by
  unfold clip
  omega

theorem clip_mul_left (B x y : Nat) :
    clip B (x*y) = clip B (clip B x*y) := by
  unfold clip
  by_cases hx : x ≤ B
  · simp [Nat.min_eq_right hx]
  by_cases y0 : y = 0
  · simp [y0]
  have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr y0
  have hb : B ≤ x := by omega
  have h1 : B ≤ B*y := by
    simpa using Nat.mul_le_mul_left B hy
  have h2 : B*y ≤ x*y := Nat.mul_le_mul_right y hb
  rw [Nat.min_eq_left (h1.trans h2), Nat.min_eq_left hb, Nat.min_eq_left h1]

theorem clip_mul (B x y : Nat) :
    clip B (x*y) = clip B (clip B x*clip B y) := by
  rw [clip_mul_left B x y, Nat.mul_comm (clip B x) y,
    clip_mul_left B y (clip B x), Nat.mul_comm]

theorem clip_fold_list (B : Nat) (L : List Nat) :
    clip B L.sum = clip B (L.map (clip B)).sum := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    simp only [List.sum_cons,List.map_cons]
    calc
      clip B (v + L.sum) = clip B (clip B v + clip B L.sum) := clip_add B v L.sum
      _ = clip B (clip B (clip B v) + clip B (List.map (clip B) L).sum) := by
        rw [ih]; simp [clip]
      _ = clip B (clip B v + (List.map (clip B) L).sum) :=
        (clip_add B (clip B v) (List.map (clip B) L).sum).symm

theorem observe_at_most (K a : Nat) :
    (0 < a ∧ a ≤ K) ↔ (0 < clip (K+1) a ∧ clip (K+1) a ≤ K) := by
  unfold clip
  omega

open scoped BigOperators

section Live
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def advance (x : ι → Nat) (W : ι → κ → Nat) (j : κ) : Nat :=
  ∑ i, x i * W i j

theorem total_advance (x : ι → Nat) (W : ι → κ → Nat) :
    (∑ j, advance x W j) = ∑ i, x i * (∑ j, W i j) := by
  simp only [advance, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem live_count_mono (x : ι → Nat) (W : ι → κ → Nat)
    (live : ∀ i, 0 < x i → 1 ≤ ∑ j, W i j) :
    (∑ i, x i) ≤ ∑ j, advance x W j := by
  rw [total_advance]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : x i = 0
  · simp [h]
  have := Nat.mul_le_mul_left (x i) (live i (Nat.pos_of_ne_zero h))
  simpa using this

theorem live_count_strict (x : ι → Nat) (W : ι → κ → Nat)
    (live : ∀ i, 0 < x i → 1 ≤ ∑ j, W i j)
    (fork : ∃ i, 0 < x i ∧ 1 < ∑ j, W i j) :
    (∑ i, x i) < ∑ j, advance x W j := by
  rw [total_advance]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : x i = 0
    · simp [h]
    have := Nat.mul_le_mul_left (x i) (live i (Nat.pos_of_ne_zero h))
    simpa using this
  · obtain ⟨i, hx, hf⟩ := fork
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have := Nat.mul_lt_mul_of_pos_left hf hx
    simpa using this

theorem live_count_neutral (x : ι → Nat) (W : ι → κ → Nat)
    (live : ∀ i, 0 < x i → (∑ j, W i j) = 1) :
    (∑ j, advance x W j) = ∑ i, x i := by
  rw [total_advance]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = 0
  · simp [h]
  rw [live i (Nat.pos_of_ne_zero h), Nat.mul_one]

end Live

theorem neutral_run_gap (states length branches count : Nat)
    (hs : 0 < states) (h : length < (branches+1)*states)
    (hc : branches+1 ≤ count) :
    1 + length / states ≤ count := by
  have h' : length / states < branches+1 :=
    (Nat.div_lt_iff_lt_mul hs).mpr h
  omega

#print axioms neutral_run_gap
#print axioms live_count_neutral
#print axioms live_count_mono
#print axioms live_count_strict
#print axioms clip_add
#print axioms clip_mul
#print axioms clip_fold_list
#print axioms observe_at_most

end SaturatedTransfer
