import Mathlib
namespace SparseOutsiderBalance
def pathScore {α : Type*} (f : α → α → ℚ) : List α → ℚ
  | a::b::tail => f a b + pathScore f (b::tail)
  | _ => 0

theorem pathScore_insert_le {α : Type*} (f : α → α → ℚ)
    (x : α) (c : ℚ) (p q : List α)
    (hc : -1 ≤ c ∧ c ≤ 1)
    (hbound : ∀ a b, -1 ≤ f a b)
    (hp : ∀ a ∈ p, f a x = c)
    (hq : ∀ b ∈ q, f x b = -c) :
    pathScore f (p ++ x::q) ≤ 1 + pathScore f (p ++ q) := by
  induction p with
  | nil =>
    cases q with
    | nil => simp [pathScore]
    | cons b q =>
      have hb := hq b (by simp)
      simp only [List.nil_append, pathScore]
      linarith [hc.1]
  | cons a p ih =>
    cases p with
    | nil =>
      have ha := hp a (by simp)
      cases q with
      | nil =>
        simp only [List.cons_append, List.nil_append, pathScore]
        linarith [hc.2]
      | cons b q =>
        have hb := hq b (by simp)
        simp only [List.cons_append, List.nil_append, pathScore]
        linarith [hbound a b]
    | cons b p =>
      have h := ih (fun z hz => hp z (by exact List.mem_cons_of_mem _ hz))
      change f a b + pathScore f ((b::p) ++ x::q) ≤
        1 + (f a b + pathScore f ((b::p) ++ q))
      linarith

theorem pathScore_eq_zero {α : Type*} (f : α → α → ℚ) :
    ∀ (l : List α), (∀ a ∈ l, ∀ b ∈ l, f a b = 0) → pathScore f l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a::b::l, h => by
    have hab := h a (by simp) b (by simp)
    have ht := pathScore_eq_zero f (b::l) fun x hx y hy =>
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    change f a b + pathScore f (b::l) = 0
    rw [hab, ht, add_zero]

inductive Peel {α : Type*} (f : α → α → ℚ) : ℕ → List α → Prop
  | base (l : List α) (h : ∀ a ∈ l, ∀ b ∈ l, f a b = 0) : Peel f 0 l
  | step {k : ℕ} (x : α) (c : ℚ) (p q : List α) (hc : -1 ≤ c ∧ c ≤ 1)
      (hp : ∀ a ∈ p, f a x = c) (hq : ∀ b ∈ q, f x b = -c)
      (h : Peel f k (p ++ q)) : Peel f (k+1) (p ++ x::q)

theorem peel_bound {α : Type*} {f : α → α → ℚ}
    (hbound : ∀ a b, -1 ≤ f a b) {k : ℕ} {l : List α}
    (h : Peel f k l) : pathScore f l ≤ k := by
  induction h with
  | base l h =>
    rw [pathScore_eq_zero f l h]
    norm_num
  | @step k x c p q hc hp hq _ ih =>
    have hs := pathScore_insert_le f x c p q hc hbound hp hq
    push_cast
    linarith
theorem strict_weighted_mix (p bound rest : ℚ) (hp : 0 < p) (hb : 0 < bound)
    (hr : rest ≤ (1-p)*bound) : rest < bound := by
  nlinarith [mul_pos hp hb]
end SparseOutsiderBalance
#print axioms SparseOutsiderBalance.pathScore_insert_le

#print axioms SparseOutsiderBalance.peel_bound
