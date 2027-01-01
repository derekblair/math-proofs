import URMCounterRows
import URMStreamWordTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
open Linker.Producer Stream URMChoice
variable {b : ℕ}

def rawExtra (m : ℕ) (t : Tree b) := ((rawStates m t).map rowExtra).sum

def readerExtra (m : ℕ) (t : Tree b) :=
  Child.scans m (Child.twice rowExtra) t +
    (rawExtra m t + collectionSum probeExtra (incoming (compile (base m : Word m) t))) +
    extraCost (depth b)*(3*Tags.count (rawStates m t))

theorem twice_le (us : List (State b)) :
    Child.twice rowExtra us ≤ 8*Child.twice Raw.gates us := by
  rw [Child.twice,Child.twice,mul_left_comm 8 2]
  exact Nat.mul_le_mul_left 2 (row_sum us)

theorem children_le (m : ℕ) (t : Tree b) :
    Child.scans m (Child.twice rowExtra) t ≤ 8*Child.nodeGates m t := by
  cases t with
  | empty => simp only [Child.nodeGates,Child.scans,mul_zero,le_refl]
  | add _ t | drop _ t | edge _ _ _ _ _ t => exact twice_le (keys m t)
  | join l r =>
    rw [Child.nodeGates,Child.scans,Child.scans,mul_add 8,
      mul_left_comm 8 (keys m l).length]
    exact Nat.add_le_add (twice_le _) (Nat.mul_le_mul_left _ (twice_le _))

theorem reader_le (m : ℕ) (t : Tree b) : readerExtra m t ≤ 8*readerGates m t := by
  have tags : extraCost (depth b)*(3*Tags.count (rawStates m t)) ≤ 8*Tags.nodeGates m t := by
    rw [Tags.nodeGates,← mul_assoc 8]
    exact Nat.mul_le_mul_right _ (extra_le _)
  rw [readerExtra,readerGates,collectionGates,mul_add 8,mul_add 8,mul_add 8]
  exact Nat.add_le_add (Nat.add_le_add (children_le m t)
    (Nat.add_le_add (row_sum (rawStates m t)) (collect_le (incoming (compile (base m : Word m) t))))) tags

theorem tree_le (m : ℕ) (t : Tree b) :
    total (readerExtra m) t + total (rawExtra m) t ≤
      8*(total (readerGates m) t + total (Raw.nodeCost m) t) := by
  have scale (p q : Tree b → ℕ) (h : ∀ c, p c ≤ 8*q c) : total p t ≤ 8*total q t := by
    rw [mul_comm 8,← Child.total_mul]
    exact Child.total_le _ _ (fun c => by rw [mul_comm (q c)]; exact h c) t
  rw [mul_add 8]
  exact Nat.add_le_add (scale _ _ (reader_le m)) (scale _ _ (fun c => row_sum (rawStates m c)))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.twice_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.children_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.reader_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.tree_le
