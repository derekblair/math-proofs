import HasseEdgeLines

/-! Cancel opposite signed codes within each batch after removing the
affine visits. A nonpositive code can consume one opposite occurrence
from its suffix. A positive code stays available to earlier entries.
The sum identity needs no hypothesis on the order or the signs. -/
namespace HasseCounting.Stack.Minor.Residue
set_option maxHeartbeats 1000000

private def takeOne (x : ℤ) : List ℤ → Option (List ℤ)
  | [] => none
  | y :: ys => if x = y then some ys else (takeOne x ys).map (y :: ·)

private theorem takeOne_sum (f : ℤ → ℕ) (x : ℤ) (xs ys : List ℤ)
    (ok : takeOne x xs = some ys) :
    (xs.map f).sum = f x + (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp [takeOne] at ok
  | cons y xs ih =>
    rw [takeOne] at ok
    by_cases eq : x = y
    · simp only [ite_eq_left eq, Option.some.injEq] at ok
      rw [eq, ok, List.map_cons, List.sum_cons]
    rw [ite_eq_right eq] at ok
    cases h : takeOne x xs with
    | none => simp [h] at ok
    | some zs =>
      simp only [h, Option.map_some, Option.some.injEq] at ok
      rw [← ok, List.map_cons, List.sum_cons, ih zs h, List.map_cons, List.sum_cons,
        Nat.add_left_comm]

/-- First list gives one representative per pair. Second list contains
the actual remaining codes, keeping their multiplicities and signs. -/
def cancel : List ℤ → List ℤ × List ℤ
  | [] => ([], [])
  | x :: xs =>
    let rest := cancel xs
    if Affine.selected x then rest else
      if 0 < x then (rest.1, x :: rest.2) else
        match takeOne (-x) rest.2 with
        | some ys => (x :: rest.1, ys)
        | none => (rest.1, x :: rest.2)

theorem cancel_sum (f : ℤ → ℕ) (xs : List ℤ) :
    (xs.map (fun x => if Affine.selected x then 0 else f x)).sum =
      ((cancel xs).1.map (fun x => f x + f (-x))).sum + ((cancel xs).2.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, cancel]
    by_cases line : Affine.selected x = true
    · simp only [ite_eq_left line, Nat.zero_add]
    simp only [ite_eq_right line]
    by_cases pos : 0 < x
    · simp only [ite_eq_left pos, List.map_cons, List.sum_cons]
      omega
    simp only [ite_eq_right pos]
    cases h : takeOne (-x) (cancel xs).2 with
    | none =>
      simp only [List.map_cons, List.sum_cons]
      omega
    | some ys =>
      have price := takeOne_sum f (-x) _ _ h
      simp only [List.map_cons, List.sum_cons]
      omega

def pairedCodes (b : ℕ) := (cancel (batchCodes b)).1
def singleCodes (b : ℕ) := (cancel (batchCodes b)).2

theorem batch_split (b : ℕ) (f : ℤ → ℕ) :
    batch (fun x => if Affine.selected x then 0 else f x) b =
      ((pairedCodes b).map (fun x => f x + f (-x))).sum + ((singleCodes b).map f).sum :=
  cancel_sum f (batchCodes b)

end HasseCounting.Stack.Minor.Residue
