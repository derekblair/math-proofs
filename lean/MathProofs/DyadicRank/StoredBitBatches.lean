import MathProofs.DyadicRank.TaggedBlock
import Mathlib.Tactic.Ring

/-! Word and step counts for one merge level of Section 582. The batches
at one level draw their candidates from disjoint source intervals, so
their sizes sum to at most the shore size. Every batch has at most twice
the rank bound as candidates, and every hit belongs to one batch. -/
namespace DyadicRank.StoredBit

theorem cube_le {a r : ℕ} (h : a ≤ 2 * r) : a ^ 3 ≤ (2 * r) ^ 2 * a := by
  have h0 : a ^ 3 = a * a * a := by
    show a ^ (2 + 1) = a * a * a
    rw [Nat.pow_add, Nat.pow_two, Nat.pow_one]
  calc a ^ 3 = a * a * a := h0
    _ ≤ (2 * r) * (2 * r) * a := Nat.mul_le_mul_right a (Nat.mul_le_mul h h)
    _ = (2 * r) ^ 2 * a := by rw [Nat.pow_two]

theorem cubes_sum {α : Type} (r : ℕ) (l : List α) (f : α → ℕ) (hl : ∀ a ∈ l, f a ≤ 2 * r) :
    (l.map (fun a => (f a) ^ 3)).sum ≤ (2 * r) ^ 2 * (l.map f).sum := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha : f a ≤ 2 * r := hl a (List.mem_cons_self)
    have hl' : ∀ b ∈ l, f b ≤ 2 * r := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons]
    calc (f a) ^ 3 + (l.map (fun a => (f a) ^ 3)).sum
        ≤ (2 * r) ^ 2 * f a + (2 * r) ^ 2 * (l.map f).sum :=
          Nat.add_le_add (cube_le ha) (ih hl')
      _ = (2 * r) ^ 2 * (f a + (l.map f).sum) := by rw [Nat.mul_add]

theorem cubes_le {α : Type} (r n : ℕ) (l : List α) (f : α → ℕ) (hl : ∀ a ∈ l, f a ≤ 2 * r)
    (hs : (l.map f).sum ≤ n) : (l.map (fun a => (f a) ^ 3)).sum ≤ (2 * r) ^ 2 * n :=
  (cubes_sum r l f hl).trans (Nat.mul_le_mul_left _ hs)

theorem batch_words (a m : ℕ) : a + 2 * m + a ^ 2 + a + a + a * (a + 1) = 2 * m + 2 * a ^ 2 + 4 * a := by
  ring

/-- Products of candidates with hits, summed over one level. -/
theorem hits_le (r : ℕ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 ≤ 2 * r) :
    (l.map (fun p => p.1 * p.2)).sum ≤ 2 * r * (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : p.1 ≤ 2 * r := hl p (List.mem_cons_self)
    have hl' : ∀ q ∈ l, q.1 ≤ 2 * r := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    calc p.1 * p.2 + (l.map (fun p => p.1 * p.2)).sum
        ≤ 2 * r * p.2 + 2 * r * (l.map Prod.snd).sum :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hp) (ih hl')
      _ = 2 * r * (p.2 + (l.map Prod.snd).sum) := by rw [Nat.mul_add]

/-- Three separate sums for the steps of one level. -/
theorem split_steps (l : List (ℕ × ℕ)) :
    (l.map (fun p => 1 + p.1 * p.2 + p.1 ^ 3)).sum = l.length +
      (l.map (fun p => p.1 * p.2)).sum + (l.map (fun p => p.1 ^ 3)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

/-- One merge level of the column loop, counting an inverse as one step. -/
theorem batches_le (r n e : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 ≤ 2 * r)
    (hk : l.length ≤ n) (hm : (l.map Prod.snd).sum ≤ e)
    (hn : (l.map Prod.fst).sum ≤ n) :
    (l.map (fun p => 1 + p.1 * p.2 + p.1 ^ 3)).sum ≤ n + 2 * r * e + (2 * r) ^ 2 * n := by
  have h₁ : (l.map (fun p => p.1 * p.2)).sum ≤ 2 * r * e :=
    (hits_le r l hl).trans (Nat.mul_le_mul_left _ hm)
  have h₂ : (l.map (fun p => p.1 ^ 3)).sum ≤ (2 * r) ^ 2 * n := cubes_le r n l Prod.fst hl hn
  rw [split_steps]
  omega

/-- The same bound at every one of L levels. -/
theorem levels_le (L c : ℕ) (f : ℕ → ℕ) (h : ∀ i < L, f i ≤ c) :
    ((List.range L).map f).sum ≤ L * c := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Nat.succ_mul]
    have hf : f L ≤ c := h L (Nat.lt_succ_self L)
    have hi : ((List.range L).map f).sum ≤ L * c :=
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    omega

end DyadicRank.StoredBit
