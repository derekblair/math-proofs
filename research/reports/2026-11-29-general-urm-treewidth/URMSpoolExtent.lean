import URMSpoolHead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open KeyBits Linker.Template Linker.Producer

theorem early_body (xs l f t g : List Bool) (n j : ℕ) (le : j ≤ xs.length) :
    let src := cells xs (false::l)
    drive .plain j ⟨src,f⟩ ⟨t,g⟩ n = none ∧ drive .marked j ⟨src,f⟩ ⟨t,g⟩ n = none := by
  induction xs generalizing f t g n j with
  | nil =>
    have h : j = 0 := Nat.eq_zero_of_le_zero le
    subst j
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j =>
      have h : j ≤ xs.length := Nat.le_of_succ_le_succ le
      exact ⟨(ih (x::true::f) (x::t) g.tail (n+7) j h).1,
        (ih (x::true::f) (true::x::t) g.tail.tail (n+9) j h).2⟩

theorem early_marks (i : ℕ) (l f t g : List Bool) (n j : ℕ) (le : j ≤ i) :
    drive .unary j ⟨tag i l,f⟩ ⟨t,g⟩ n = none := by
  induction i generalizing f t g n j with
  | zero =>
    have h : j = 0 := Nat.eq_zero_of_le_zero le
    subst j
    rfl
  | succ i ih =>
    cases j with
    | zero => rfl
    | succ j =>
      exact ih (true::f) (true::true::t) g.tail.tail (n+7) j (Nat.le_of_succ_le_succ le)

theorem cells_length (xs s : List Bool) :
    (cells xs s).length = 2*xs.length + s.length := by
  induction xs <;> simp_all only [cells,List.length_nil,List.length_cons] <;> omega

/-- Final release from the actual archive. Its live extent is exact.
Popping it leaves every source cell free and retains the suffix of
the destination. No earlier observation has seen the stop. -/
theorem release_head {b k : ℕ} (n m : ℕ) (o : Outline b k) (tail f g : List Bool) :
    let a := (visit n m o ⟨[false],2⟩).archive
    let L := (tape (description n m o)).length
    a.bits.length = 2*L+1 ∧
      Matches (drive .plain (L+1) ⟨a.bits,f⟩ ⟨tail,g⟩ a.cost)
        (generate n m o tail) f g (2*L+1) L ∧
      ∀ j ≤ L, drive .plain j ⟨a.bits,f⟩ ⟨tail,g⟩ a.cost = none := by
  let a := (visit n m o ⟨[false],2⟩).archive
  let xs := tape (description n m o)
  have eq : a.bits = cells xs.reverse [false] := (visit n m o ⟨[false],2⟩).added.1
  change a.bits.length = 2*xs.length+1 ∧
    Matches (drive .plain (xs.length+1) ⟨a.bits,f⟩ ⟨tail,g⟩ a.cost)
      (turn false a.bits tail a.cost) f g (2*xs.length+1) xs.length ∧
    ∀ j ≤ xs.length, drive .plain j ⟨a.bits,f⟩ ⟨tail,g⟩ a.cost = none
  rw [eq,cells_length,List.length_reverse]
  refine ⟨rfl,?_,?_⟩
  · simpa only [List.length_reverse] using plain_head xs.reverse [] f tail g a.cost
  · intro j le
    have h : j ≤ xs.reverse.length := by rw [List.length_reverse]; exact le
    exact (early_body xs.reverse [] f tail g a.cost j h).1

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.early_body
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.early_marks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.cells_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.release_head
