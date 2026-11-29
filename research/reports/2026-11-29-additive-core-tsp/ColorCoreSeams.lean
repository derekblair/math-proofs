import Mathlib

namespace ColorCoreSeams

def pairCost {α : Type*} (w : α → α → ℤ) : List α → ℤ
  | x :: y :: xs => w x y + pairCost w (y :: xs)
  | _ => 0

def tripleCost {α : Type*} (w : α → α → α → ℤ) : List α → ℤ
  | x :: y :: z :: xs => w x y z + tripleCost w (y :: z :: xs)
  | _ => 0

def pairBoundary {α : Type*} (w : α → α → ℤ) (L R : List α) : ℤ :=
  match L, R with
  | x :: _, y :: _ => w x y
  | _, _ => 0

def tripleBoundary {α : Type*} (w : α → α → α → ℤ) (L R : List α) : ℤ :=
  (match L, R with
    | x :: u :: _, y :: _ => w u x y
    | _, _ => 0) +
  (match L, R with
    | x :: _, y :: v :: _ => w x y v
    | _, _ => 0)


theorem tailBoundary_cons {α : Type*} (k : ℕ) (x : α) (L : List α)
    (h : k ≤ L.length) : (x :: L).reverse.take k = L.reverse.take k := by
  rw [List.reverse_cons, List.take_append_of_le_length]
  simpa using h

theorem pairCost_append {α : Type*} (w : α → α → ℤ) (L R : List α) :
    pairCost w (L ++ R) =
      pairCost w L + pairCost w R + pairBoundary w (L.reverse.take 1) (R.take 1) := by
  induction L with
  | nil =>
    simp [pairCost, pairBoundary]
  | cons x L ih =>
    cases L with
    | nil =>
      cases R with
      | nil => simp [pairCost, pairBoundary]
      | cons y R => simp [pairCost, pairBoundary]; ring
    | cons y L =>
      rw [tailBoundary_cons 1 x (y :: L) (by simp)]
      rw [List.cons_append, List.cons_append]
      simp only [pairCost]
      simp only [List.cons_append] at ih
      rw [ih]
      ring

theorem tripleCost_append {α : Type*} (w : α → α → α → ℤ) (L R : List α) :
    tripleCost w (L ++ R) =
      tripleCost w L + tripleCost w R + tripleBoundary w (L.reverse.take 2) (R.take 2) := by
  induction L with
  | nil =>
    simp [tripleCost, tripleBoundary]
  | cons x L ih =>
    cases L with
    | nil =>
      cases R with
      | nil => simp [tripleCost, tripleBoundary]
      | cons y R =>
        cases R with
        | nil => simp [tripleCost, tripleBoundary]
        | cons z R => simp [tripleCost, tripleBoundary]; ring
    | cons y L =>
      cases L with
      | nil =>
        cases R with
        | nil => simp [tripleCost, tripleBoundary]
        | cons z R =>
          cases R with
          | nil => simp [tripleCost, tripleBoundary]
          | cons v R => simp [tripleCost, tripleBoundary]; ring
      | cons z L =>
        rw [tailBoundary_cons 2 x (y :: z :: L) (by simp)]
        rw [List.cons_append, List.cons_append, List.cons_append]
        simp only [tripleCost]
        simp only [List.cons_append] at ih
        rw [ih]
        ring

#print axioms pairCost_append
#print axioms tripleCost_append

end ColorCoreSeams
