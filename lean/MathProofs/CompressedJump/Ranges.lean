import MathProofs.CompressedJump.Compute

/-! # Division operands and residual arithmetic at a single state -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

open Work

/-- The two guarded small-divisor operations. A zero denominator
is a skipped slot. Suppress gap division outside the strict branch. -/
def stockRow (r : Int) (m : Nat) : Row := ⟨(r-1).toNat,m⟩

def gapRow (G : Int) (m : Nat) : Row :=
  if G ≤ m ∨ m ≤ 1 then ⟨0,0⟩ else ⟨(G-m-1).toNat,m-1⟩

def quotient (d : Row) := if d.divisor = 0 then 0 else d.dividend / d.divisor

theorem stock_eval (r : Int) (m : Nat) :
    quotient (stockRow r m) = (r-1).toNat / m := by
  by_cases h : m = 0 <;> simp [quotient,stockRow,h]

theorem gap_eval (N m : Nat) (G : Int) :
    gapLimit N m G = if G ≤ m then 0 else if m = 1 then N else 1 + quotient (gapRow G m) := by
  by_cases h : G ≤ m
  · simp [gapLimit,h]
  by_cases le : m ≤ 1
  · have zero : m-1 = 0 := by omega
    simp [gapLimit,h,gapRow,le,quotient,zero]
  · have nz : m-1 ≠ 0 := by omega
    simp [gapLimit,h,gapRow,le,quotient,nz]

variable {s : Data α} {r : α → Int} {A : List α} {q : Nat}

/-- All word-size obligations for a scheduler decision. Quantification
over sublists is unnecessary: even the full carrier is safe. -/
structure Range (s : Data α) (q : Nat) (r : α → Int) : Prop where
  valid : Safe s.N s.h r
  heights : ∀ a, 0 ≤ value s r a ∧ value s r a ≤ s.N
  peaks : ∀ A, 0 ≤ high s A r ∧ high s A r ≤ s.N
  limits : ∀ A, rounds s.N A r (value s r) (high s A r) ≤ s.N
  stocks : ∀ a m, m ≤ q → (stockRow (r a) m).dividend ≤ s.N ∧
    (stockRow (r a) m).divisor ≤ q
  gaps : ∀ a A m, m ≤ q →
    let row := gapRow (value s r a - high s A r) m
    row.dividend ≤ s.N ∧ row.divisor ≤ q
  paired : ∀ a A, A.length ≤ q →
    let H := high s A r
    let m := (group s A r H).length
    m ≤ q ∧ pairedRounds s.N A r (value s r) H a m ≤ s.N

theorem state_range (safe : Safe s.N s.h r) (q : Nat) : Range s q r := by
  have h (a) : 0 ≤ value s r a ∧ value s r a ≤ s.N := by
    change 0 ≤ (s.h a : Int) + r a ∧ _ ≤ _
    have := safe a
    exact ⟨by omega,this.2⟩
  have peak (A) : 0 ≤ high s A r ∧ high s A r ≤ s.N := by
    have le : upperMax (fun a => (value s r a).toNat) A ≤ s.N :=
      upperMax_le.mpr fun a _ => by have := h a;omega
    unfold high;omega
  have lim (A) : rounds s.N A r (value s r) (high s A r) ≤ s.N :=
    ((le_cap ..).mp le_rfl).1
  refine ⟨safe,h,peak,lim,?_,?_,?_⟩
  · intro a m le
    have := safe a
    simp only [stockRow];omega
  · intro a A m le
    have := h a
    have := peak A
    simp only [gapRow]
    split <;> simp only <;> omega
  · intro a A le
    exact ⟨(group_size ..).trans le,(min_le_left ..).trans (lim A)⟩

theorem step_times [DecidableEq α] (bounds : Range s q r) (x y : α) (mode : Mode) :
    (step s A r x y mode).times ≤ s.N+1 := by
  simp only [step]
  split
  · exact Nat.le_add_left ..
  split
  · next d _ =>
    simp only [leadMove]
    split
    · exact Nat.le_add_left ..
    split
    · exact Nat.le_add_left ..
    · exact ((min_le_left ..).trans (bounds.limits (A.erase d))).trans (by omega)
  · simp only [tieMove]
    split
    · exact Nat.le_add_left ..
    split
    · exact (bounds.limits _).trans (by omega)
    · exact Nat.le_add_left ..

end CompressedJump.Scheduler.Fast.RAM
