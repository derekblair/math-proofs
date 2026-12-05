import Lean
namespace ComparisonRectangles
def row (f : α → β → Nat) (a : α) : List β → Nat
  | [] => 0
  | b::bs => f a b + row f a bs

def pairSum (f : α → β → Nat) (a : List α) (b : List β) : Nat :=
  (a.map (fun x => row f x b)).sum

theorem row_append (f : α → β → Nat) (a : α) (ys zs : List β) :
    row f a (ys++zs) = row f a ys + row f a zs := by
  induction ys with
  | nil => simp [row]
  | cons y ys ih =>
    simp only [List.cons_append,row,ih]
    omega

theorem pair_append_left (f : α → β → Nat) (a b : List α) (cs : List β) :
    pairSum f (a++b) cs = pairSum f a cs + pairSum f b cs := by simp [pairSum]

theorem pair_append_right (f : α → β → Nat) (as : List α) (b c : List β) :
    pairSum f as (b++c) = pairSum f as b + pairSum f as c := by
  induction as with
  | nil => simp [pairSum]
  | cons a as ih =>
    simp only [pairSum,List.map_cons,List.sum_cons] at *
    rw [row_append,ih]
    omega

theorem row_congr (f g : α → β → Nat) (a : α) (bs : List β)
    (h : ∀ b ∈ bs, f a b = g a b) :
    row f a bs = row g a bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [row]
    rw [h b (by simp), ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem pair_congr (f g : α→β→Nat) (as : List α) (bs : List β)
    (h : ∀ a ∈ as, ∀ b ∈ bs, f a b = g a b) :
    pairSum f as bs = pairSum g as bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [pairSum,List.map_cons,List.sum_cons] at *
    rw [row_congr f g a bs (h a (by simp)),ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem four_rectangles (cmp : α→β→Bool)
    (f : Bool→α→β→Nat) (a0 a1 : List α) (b0 b1 : List β)
    (h01 : ∀ a ∈ a0, ∀ b ∈ b1, cmp a b = true)
    (h10 : ∀ a ∈ a1, ∀ b ∈ b0, cmp a b = false) :
    pairSum (fun a b => f (cmp a b) a b) (a0++a1) (b0++b1) =
      pairSum (fun a b => f (cmp a b) a b) a0 b0 +
      pairSum (fun a b => f (cmp a b) a b) a1 b1 +
      pairSum (f true) a0 b1 + pairSum (f false) a1 b0 := by
  rw [pair_append_left,pair_append_right,pair_append_right]
  rw [pair_congr _ (f true) a0 b1 (by intro a ha b hb; rw [h01 a ha b hb]),
      pair_congr _ (f false) a1 b0 (by intro a ha b hb; rw [h10 a ha b hb])]
  omega

#print axioms four_rectangles
end ComparisonRectangles
