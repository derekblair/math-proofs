import URMHeadCycle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

def prefixFee (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => prefixFee n m j + stepFee n m j

theorem execute_spec (n m r : ℕ) (t b : List Bool) :
    let z := execute n m r t b
    z.pass = executeList n m b t r ∧ z.bank = b ∧ z.extra = prefixFee n m r := by
  induction r with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨pass,bank,fee⟩ := ih
    simp only [execute_succ,cycle_eq,pass,bank,fee,executeList,prefixFee,and_self]

theorem execute_space (n m r : ℕ) (t b : List Bool) :
    let z := execute n m r t b
    contents ⟨z.saved,z.pass.rest⟩ = t ∧ z.saved.length ≤ codeBits n m r := by
  induction r with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ j ih =>
    let z := execute n m j t b
    obtain ⟨inv,bound⟩ := port_space (blockLayout n m j) z.saved z.pass.rest
    simp only [execute_succ,cycle_eq,advance,codeBits]
    exact ⟨inv.trans ih.1,bound.trans (Nat.add_le_add_right ih.2 _)⟩

theorem step_paid (n m j : ℕ) (b : List Bool) (u : Pass) :
    let v := advance n m j b u
    12*u.reads+8*u.gates+u.writes+stepFee n m j ≤ 12*v.reads+8*v.gates+v.writes := by
  have a := block_paid b u.stack (fetch (blockLayout n m j) u.rest).value
  simp only [advance,stepFee,read_size,emit_spec,record_length]
  omega

theorem prefix_paid (n m r : ℕ) (t b : List Bool) :
    let u := executeList n m b t r
    prefixFee n m r ≤ 12*u.reads+8*u.gates+u.writes := by
  induction r with
  | zero => exact le_rfl
  | succ j ih =>
    exact (Nat.add_le_add_right ih (stepFee n m j)).trans
      (step_paid n m j b (executeList n m b t j))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.execute_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.execute_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.step_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.prefix_paid
