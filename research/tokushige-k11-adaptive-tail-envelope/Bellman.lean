import Std

namespace Tokushige34.Bellman

abbrev Law (Y : Type) := List (Y × Nat)
abbrev Bank (Y : Type) := List (Law Y)

def eval {Y : Type} (law : Law Y) (f : Y → Nat) : Nat :=
  (law.map fun (y,n) => n*f y).sum

theorem eval_mono {Y : Type} (law : Law Y) (f g : Y → Nat)
    (h : ∀ y, f y ≤ g y) : eval law f ≤ eval law g := by
  induction law with
  | nil => simp [eval]
  | cons x xs ih =>
    rcases x with ⟨y,n⟩
    simp only [eval, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left n (h y)) ih

def maxEval {Y : Type} (bank : Bank Y) (f : Y → Nat) : Nat :=
  bank.foldr (fun law tail => max (eval law f) tail) 0

theorem eval_le_maxEval {Y : Type} (bank : Bank Y) (law : Law Y)
    (f : Y → Nat) (h : law ∈ bank) : eval law f ≤ maxEval bank f := by
  induction bank with
  | nil => simp at h
  | cons first rest ih =>
    simp only [List.mem_cons] at h
    simp only [maxEval, List.foldr_cons]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def fixedValue {S Y : Type} (step : S → Y → S) (failure : S → Nat)
    (laws : List (Law Y)) (state : S) : Nat :=
  match laws with
  | [] => failure state
  | law::rest => eval law (fun y => fixedValue step failure rest (step state y))

def bellmanValue {S Y : Type} (step : S → Y → S) (failure : S → Nat)
    (banks : List (Bank Y)) (state : S) : Nat :=
  match banks with
  | [] => failure state
  | bank::rest => maxEval bank (fun y => bellmanValue step failure rest (step state y))

def compatible {Y : Type} (laws : List (Law Y)) (banks : List (Bank Y)) : Prop :=
  match laws,banks with
  | [],[] => True
  | law::laws, bank::banks => law ∈ bank ∧ compatible laws banks
  | _,_ => False

theorem successive_max_domination {S Y : Type} (step : S → Y → S) (failure : S → Nat)
    (laws : List (Law Y)) (banks : List (Bank Y)) (state : S)
    (h : compatible laws banks) :
    fixedValue step failure laws state ≤ bellmanValue step failure banks state := by
  induction laws generalizing banks state with
  | nil =>
    cases banks
    · exact Nat.le_refl _
    · exact False.elim h
  | cons law rest ih =>
    cases banks with
    | nil => exact False.elim h
    | cons bank restBanks =>
      have hsplit : law ∈ bank ∧ compatible rest restBanks := h
      simp only [fixedValue,bellmanValue]
      exact Nat.le_trans (eval_mono law _ _ (fun y => ih restBanks (step state y) hsplit.2))
        (eval_le_maxEval bank law _ hsplit.1)

theorem eval_add {Y : Type} (law : Law Y) (f g : Y → Nat) :
    eval law (fun y => f y+g y) = eval law f+eval law g := by
  induction law with
  | nil => simp [eval]
  | cons x xs ih =>
    rcases x with ⟨y,n⟩
    simp only [eval,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

theorem eval_scale {Y : Type} (law : Law Y) (f : Y → Nat) (k : Nat) :
    eval law (fun y => k*f y) = k*eval law f := by
  induction law with
  | nil => simp [eval]
  | cons x xs ih =>
    rcases x with ⟨y,n⟩
    simp only [eval,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [Nat.mul_left_comm n k,ih]

theorem eval_cons {Y : Type} (x : Y × Nat) (xs : Law Y) (f : Y → Nat) :
    eval (x::xs) f = x.2*f x.1 + eval xs f := rfl

theorem eval_zero {Y : Type} (law : Law Y) : eval law (fun _ => 0) = 0 := by
  induction law with
  | nil => rfl
  | cons x xs ih => rw [eval_cons, ih, Nat.mul_zero, Nat.add_zero]

theorem eval_comm {Y Z : Type} (a : Law Y) (b : Law Z) (f : Y → Z → Nat) :
    eval a (fun y => eval b (fun z => f y z)) =
    eval b (fun z => eval a (fun y => f y z)) := by
  induction a with
  | nil =>
    change 0 = eval b (fun _ => 0)
    exact (eval_zero b).symm
  | cons x xs ih =>
    rcases x with ⟨y,n⟩
    rw [eval_cons]
    change n * eval b (fun z => f y z) + eval xs (fun y => eval b (fun z => f y z)) = _
    rw [ih]
    change n * eval b (fun z => f y z) + eval b (fun z => eval xs (fun y => f y z)) =
      eval b (fun z => n * f y z + eval xs (fun y => f y z))
    rw [eval_add, eval_scale]

theorem fixedValue_swap {S Y : Type} (step : S → Y → S) (failure : S → Nat)
    (a b : Law Y) (rest : List (Law Y)) (state : S)
    (hc : ∀ s y z, step (step s y) z = step (step s z) y) :
    fixedValue step failure (a::b::rest) state =
    fixedValue step failure (b::a::rest) state := by
  simp only [fixedValue]
  rw [eval_comm]
  simp only [hc]

#print axioms successive_max_domination
#print axioms fixedValue_swap
end Tokushige34.Bellman
namespace Tokushige34.Bellman

def push {Y Z : Type} (law : Law Y) (f : Y → Z) : Law Z :=
  law.map fun (y,n) => (f y,n)

theorem eval_push {Y Z : Type} (law : Law Y) (f : Y → Z) (g : Z → Nat) :
    eval (push law f) g = eval law (fun y => g (f y)) := by
  induction law with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨y,n⟩
    simp only [push,List.map_cons,eval_cons] at *
    rw [ih]

theorem eval_append {Y : Type} (left right : Law Y) (f : Y → Nat) :
    eval (left ++ right) f = eval left f + eval right f := by
  induction left with
  | nil => simp [eval]
  | cons x xs ih =>
    rcases x with ⟨y,n⟩
    simp only [List.cons_append,eval_cons,ih,Nat.add_assoc]

def product {Y Z : Type} (left : Law Y) (right : Law Z) : Law (Y × Z) :=
  left.flatMap fun (y,m) => right.map fun (z,n) => ((y,z),m*n)

theorem eval_scaled_product_row {Y Z : Type} (right : Law Z) (y : Y) (m : Nat)
    (f : Y × Z → Nat) :
    eval (right.map fun (z,n) => ((y,z),m*n)) f =
      m * eval right (fun z => f (y,z)) := by
  induction right with
  | nil => simp [eval]
  | cons x xs ih =>
    rcases x with ⟨z,n⟩
    simp only [List.map_cons,eval_cons,Nat.mul_assoc,Nat.mul_add] at *
    rw [ih]

theorem eval_product {Y Z : Type} (left : Law Y) (right : Law Z) (f : Y × Z → Nat) :
    eval (product left right) f = eval left (fun y => eval right (fun z => f (y,z))) := by
  induction left with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨y,m⟩
    simp only [product,List.flatMap_cons] at *
    rw [eval_append,eval_scaled_product_row,ih,eval_cons]

def convolve {Y : Type} (plus : Y → Y → Y) (left right : Law Y) : Law Y :=
  push (product left right) (fun (y,z) => plus y z)

theorem eval_convolve {Y : Type} (plus : Y → Y → Y) (left right : Law Y) (f : Y → Nat) :
    eval (convolve plus left right) f =
      eval left (fun y => eval right (fun z => f (plus y z))) := by
  unfold convolve
  rw [eval_push,eval_product]

#print axioms eval_convolve
end Tokushige34.Bellman
namespace Tokushige34.Bellman
def uniformOrderBounds : List Nat :=
  [20465273736, 11736053172, 5852346585, 2689895274, 1093590594, 404999652,
   143379786, 49109526, 15871728, 4949640, 1379322, 375438, 89340, 20376,
   4272, 714, 144, 12, 3]
theorem uniformOrderSlack :
    uniformOrderBounds.sum + 3980683854 = 46438023168 := by decide
end Tokushige34.Bellman
