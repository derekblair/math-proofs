import URMTableProbeFrame

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
/-- Even on truncated input the prefix taken by each loop is
independent of the query and the incoming table scratch stack. -/
theorem probeTag_split (n : ℕ) (xs : List Bool) :
    ∃ (d : ℕ) (ys tail : List Bool), xs = ys ++ tail ∧
      ∀ s, probeTag n xs s = (d,tail,ys.foldl probeBit s) := by
  induction xs generalizing n with
  | nil => exact ⟨n,[],[],rfl,fun _ => rfl⟩
  | cons x xs ih =>
    cases x with
    | false => exact ⟨n,[false],xs,rfl,fun _ => rfl⟩
    | true =>
      obtain ⟨d,ys,tail,eq,run⟩ := ih (n+1)
      exact ⟨d,true::ys,tail,congrArg (List.cons true) eq,fun s => run (probeBit s true)⟩

theorem probeFixed_split (k : ℕ) (xs : List Bool) :
    ∃ ys tail : List Bool, xs = ys ++ tail ∧
      ∀ s, probeFixed k xs s = (tail,ys.foldl probeBit s) := by
  induction k generalizing xs with
  | zero => exact ⟨[],xs,rfl,fun _ => rfl⟩
  | succ k ih =>
    cases xs with
    | nil => exact ⟨[],[],rfl,fun _ => rfl⟩
    | cons x xs =>
      obtain ⟨ys,tail,eq,run⟩ := ih xs
      exact ⟨x::ys,tail,congrArg (List.cons x) eq,fun s => run (probeBit s x)⟩

theorem probeFrame_split (b : ℕ) (xs : List Bool) :
    ∃ ys tail : List Bool, xs = ys ++ tail ∧
      ∀ s, probeFrame b xs s = (tail,ys.foldl probeBit s) := by
  obtain ⟨u,us,as',e₁,r₁⟩ := probeTag_split 0 xs
  obtain ⟨v,vs,bs',e₂,r₂⟩ := probeTag_split 0 as'
  obtain ⟨ws,tail,e₃,r₃⟩ := probeFixed_split (KeyBits.rowWidth b u v) bs'
  refine ⟨us ++ vs ++ ws,tail,?_,?_⟩
  · simp only [e₁,e₂,e₃,List.append_assoc]
  · intro s
    simp only [probeFrame,r₁,r₂,r₃,List.foldl_append]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeTag_split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeFixed_split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeFrame_split
