import MathProofs.CompressedJump.Magnitudes

/-! # Enumerating the arithmetic work of an exponent query

A zero denominator denotes a skipped row. No division is evaluated in
that branch. Both lists are actual inputs to the instrumented evaluator.
-/
namespace CompressedJump.Scheduler.Work
open Batch
variable {α : Type*}

structure Row where
  dividend : Nat
  divisor : Nat

def Row.eval (N : Nat) (d : Row) :=
  if d.divisor = 0 then N else d.dividend / d.divisor

def reduce (N : Nat) (ds : List Row) := cap N (Row.eval N) ds

theorem reduce_map (N : Nat) (g : α → Row) (xs : List α) :
    reduce N (xs.map g) = cap N (fun a => (g a).eval N) xs := by
  induction xs with
  | nil => rfl
  | cons a s ih => unfold reduce at *; simp [cap,ih]

theorem reduce_append (N : Nat) (xs ys : List Row) :
    reduce N (xs ++ ys) = min (reduce N xs) (reduce N ys) := by
  apply Nat.le_antisymm <;> apply le_of_forall_le
  all_goals simp only [reduce,le_cap,le_min_iff,List.forall_mem_append] ; tauto

variable [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (types : List α) (h : α → Nat) (tie : α → α → Bool)
    (r : α → Int) (u : List α)

def stock := types.map (fun a => Row.mk (r a).toNat (u.count a))

omit [PartialOrder α] [DecidableLE α] [DecidableLT α] in
theorem stock_eq (N : Nat) : reduce N (stock types r u) = capacity types N r u := by
  rw [stock,reduce_map]; rfl

def row (p : Option α) (x y : α) : Row :=
  if active types r y && (edge p x == edge p y) then
    ⟨(margin h tie r x y).toNat,u.count x - u.count y⟩
  else ⟨0,0⟩

theorem row_eq (N : Nat) (p : Option α) (x y : α) :
    min N ((row types h tie r u p x y).eval N) = limit types h tie N p r u x y := by
  unfold row limit deadline
  split
  · by_cases lt : u.count y < u.count x
    · simp [Row.eval,lt,Nat.ne_of_gt (Nat.sub_pos_of_lt lt)]
    · simp [Row.eval,lt,Nat.sub_eq_zero_of_le (le_of_not_gt lt)]
  · simp [Row.eval]

def comparisons (r : α → Int) (u : List α) (p : Option α) (s : List α) : List Row :=
  match s with
  | [] => []
  | x :: v => types.map (row types h tie r u p x) ++
      comparisons (spend r [x]) u (some x) v

theorem comparisons_eq (N : Nat) (p : Option α) (s : List α) :
    reduce N (comparisons types h tie r u p s) = frontier types h tie N u p r s := by
  induction s generalizing p r with
  | nil => rfl
  | cons x s ih =>
    rw [comparisons,reduce_append,ih,frontier,reduce_map]
    congr 1
    have eq (i) : i ≤ cap N (fun y => (row types h tie r u p x y).eval N) types ↔
        i ≤ cap N (limit types h tie N p r u x) types := by
      simp only [le_cap,← row_eq,le_min_iff]
      exact ⟨fun e => ⟨e.1,fun a m => ⟨e.1,e.2 _ m⟩⟩,fun e => ⟨e.1,fun a m => (e.2 _ m).2⟩⟩
    exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

theorem comparisons_size (p : Option α) (s : List α) :
    (comparisons types h tie r u p s).length = s.length * types.length := by
  induction s generalizing p r with
  | nil => simp [comparisons]
  | cons x s ih => simp [comparisons,ih,Nat.succ_mul,Nat.add_comm]

/-- All numerators stay small even in speculative comparisons in a
last copy that will end up rejected. -/
def Safe (N : Nat) (h : α → Nat) (r : α → Int) : Prop :=
  ∀ a, 0 ≤ r a ∧ (h a : Int) + r a ≤ N

def Sized (B N : Nat) (d : Row) := d.divisor ≤ B ∧ d.dividend ≤ N+B

omit [PartialOrder α] [DecidableLE α] [DecidableLT α] in
theorem stock_size {N : Nat} (ok : Safe N h r) :
    ∀ d ∈ stock types r u, Sized u.length N d := by
  intro d hd
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hd
  have := ok a
  exact ⟨List.count_le_length,by dsimp; omega⟩

theorem comparisons_bound {N : Nat} (p : Option α) (s : List α)
    (ok : ∀ a, (s.length : Int) - u.length ≤ r a ∧ (h a : Int) + r a ≤ N) :
    ∀ d ∈ comparisons types h tie r u p s, Sized u.length N d := by
  induction s generalizing p r with
  | nil => simp [comparisons]
  | cons x s ih =>
    intro d hd
    simp only [comparisons,List.mem_append,List.mem_map] at hd
    rcases hd with ⟨y,_,rfl⟩ | hd
    · unfold row
      split
      · have cx : u.count x ≤ u.length := List.count_le_length
        have := ok x
        have := ok y
        simp only [Sized,margin]
        split <;> omega
      · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · refine ih _ _ (fun a => ?_) _ hd
      have := ok a
      rw [List.length_cons] at this
      have m : [x].count a ≤ 1 := List.count_le_length
      unfold spend; omega

end CompressedJump.Scheduler.Work
