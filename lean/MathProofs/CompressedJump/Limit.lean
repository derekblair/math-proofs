import MathProofs.CompressedJump.Preview

/-!
# Last admissible index of a repeated comparison

For a fixed residue in a power the comparison margin is affine in
the copy index. A positive decrease gives a deadline by a single
small division. A nondecreasing margin needs only the initial test.
-/
namespace CompressedJump.Scheduler
open Batch

variable {α : Type*}

/-- Minimum truncated at a supplied upper bound. -/
def cap (N : Nat) (g : α → Nat) : List α → Nat
  | [] => N
  | a :: s => min (g a) (cap N g s)

theorem le_cap {N i : Nat} {g : α → Nat} {s : List α} :
    i ≤ cap N g s ↔ i ≤ N ∧ ∀ a ∈ s, i ≤ g a := by
  induction s with
  | nil => simp [cap]
  | cons a s ih => simp [cap,ih,and_left_comm]

variable [DecidableEq α]

def capacity (types : List α) (N : Nat) (r : α → Int) (u : List α) :=
  cap N (fun a => if u.count a = 0 then N else (r a).toNat / u.count a) types

def Budget (r : α → Int) (u : List α) (n : Nat) :=
  ∀ a, (n : Int) * u.count a ≤ r a

theorem le_capacity {types : List α} (all : ∀ a, a ∈ types) {w u : List α} {N i : Nat} :
    i ≤ capacity types N (inventory w) u ↔ i ≤ N ∧ Budget (inventory w) u i := by
  have eq (a) (l : i ≤ N) :
      (i ≤ if u.count a = 0 then N else (inventory w a).toNat / u.count a) ↔
        (i : Int) * u.count a ≤ inventory w a := by
    unfold inventory
    split
    · next h => simp [h,l]
    · next h =>
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
      simp only [Int.toNat_natCast,← Int.natCast_mul,Int.ofNat_le]
  rw [capacity,le_cap]
  apply and_congr_right
  intro l
  exact ⟨fun b a => (eq a l).mp (b a (all a)),fun b a _ => (eq a l).mpr (b a)⟩

def Reserve (r : α → Int) (u s : List α) (i : Nat) :=
  ∀ a, ((i : Int)+1)*u.count a + s.count a ≤ r a

variable {r : α → Int} {u s : List α} {i j : Nat}

theorem Budget.reserve {m : Nat} (b : Budget r u m) (le : i + 2 ≤ m) :
    Reserve r u u i := by
  intro a
  have x := Int.mul_le_mul_of_nonneg_right (show (i : Int)+1+1 ≤ m by omega)
    (show (0 : Int) ≤ u.count a by omega)
  rw [Int.add_mul,Int.one_mul] at x
  exact x.trans (b a)

theorem Reserve.tail {x : α} (b : Reserve r u (x :: s) i) :
    Reserve (spend r [x]) u s i := by
  intro a
  have h := b a
  rw [show x :: s = [x] ++ s by rfl,List.count_append,Int.natCast_add] at h
  unfold spend; omega

theorem Reserve.active [PartialOrder α] (b : Reserve r u s i) (x : α) :
    Active (shift r u i) x ↔ Active r x := by
  have eq (a : α) : 0 < shift r u i a ∧ 0 < r a ∨ shift r u i a = r a := by
    by_cases nil : u.count a = 0
    · exact .inr (by simp [shift,nil])
    have h := b a
    rw [Int.add_mul,Int.one_mul] at h
    have := Int.mul_nonneg (show (0 : Int) ≤ i by omega) (show (0 : Int) ≤ u.count a by omega)
    unfold shift; omega
  unfold Active
  apply and_congr
  · have := eq x; omega
  · exact forall_congr' fun a => forall_congr' fun _ => by have := eq a; omega

theorem shift_debit (r : α → Int) (u : List α) (i : Nat) (x : α) :
    spend (shift r u i) [x] = shift (spend r [x]) u i := by
  funext; simp only [shift,spend]; omega

/-- The two slopes are multiplicities in the same explicit base. -/
def deadline (N a b : Nat) (margin : Int) : Nat :=
  if b < a then min N (margin.toNat / (a-b)) else N

theorem deadline_bound (N a b : Nat) (m : Int)
    (l : i ≤ N) (ok : (i : Int) * ((a : Int)-b) ≤ m) : i ≤ deadline N a b m := by
  unfold deadline
  split
  · next lt =>
    have pos := Int.mul_nonneg (show (0 : Int) ≤ i by omega) (show (0 : Int) ≤ (a : Int)-b by omega)
    rw [le_min_iff,Nat.le_div_iff_mul_le (by omega),Int.le_toNat (by omega),
      Int.natCast_mul,Int.ofNat_sub lt.le]
    exact ⟨l,ok⟩
  · exact l

theorem before_deadline (N a b : Nat) (m : Int)
    (ok : (i : Int) * ((a : Int)-b) ≤ m) (ij : i ≤ j) (l : j ≤ deadline N a b m) :
    (j : Int) * ((a : Int)-b) ≤ m := by
  unfold deadline at l
  split at l
  · next lt =>
    have pos := Int.mul_nonneg (show (0 : Int) ≤ i by omega) (show (0 : Int) ≤ (a : Int)-b by omega)
    rw [le_min_iff,Nat.le_div_iff_mul_le (by omega),Int.le_toNat (by omega),
      Int.natCast_mul,Int.ofNat_sub lt.le] at l
    exact l.2
  · next le =>
    have := Int.mul_le_mul_of_nonpos_right (show (i : Int) ≤ j by omega)
      (show (a : Int)-b ≤ 0 by omega)
    exact this.trans ok

omit [DecidableEq α] in
theorem deadline_divisor (a b : Nat) (base : List α) (le : a ≤ base.length) (gt : b < a) :
    1 ≤ a-b ∧ a-b ≤ base.length := by omega

def margin (h : α → Nat) (tie : α → α → Bool) (r : α → Int) (x y : α) :=
  (h x : Int) + r x - ((h y : Int) + r y) - (if tie y x then 0 else 1)

theorem leads_linear (h : α → Nat) (tie : α → α → Bool) (x y : α) :
    Leads (table h tie) (shift r u i) x y ↔
    (i : Int)*((u.count x : Int) - u.count y) ≤ margin h tie r x y := by
  unfold Leads margin
  simp only [table,shift,Int.mul_sub]
  cases tie y x <;> simp <;> omega

end CompressedJump.Scheduler
