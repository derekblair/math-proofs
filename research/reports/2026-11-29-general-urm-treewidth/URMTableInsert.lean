import URMTableSearch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Template Linker.Producer Sequential URMChoice
variable {b : ℕ}

/-- The arbitrary trailing bits need never be read or copied. Both
the output order and the exact comparison gate count are preserved. -/
theorem place_eq (u : State b) (xs : List (State b)) (tail : List Bool) :
    let a := place b (encodeKey u) (pack xs ++ tail)
    a.value = pack (remember u xs).value ++ tail ∧ a.gates = (remember u xs).gates := by
  induction xs with
  | nil => simp only [pack,List.cons_append,List.nil_append,place_stop,remember,
      List.append_assoc] <;> exact ⟨rfl,rfl⟩
  | cons v xs ih =>
    obtain ⟨bits,gates⟩ := ih
    by_cases h : (equalKey u v).value = true
    · simp only [pack,List.cons_append,List.append_assoc,place_row,remember,if_pos h] <;> exact ⟨rfl,rfl⟩
    · simp only [pack,List.cons_append,List.append_assoc,place_row,remember,if_neg h,
        bits,gates] <;> exact ⟨rfl,rfl⟩

/-- Both loops test for exhaustion. The test ending the entire
restore is charged to the extra position per search. -/
def insertTests (b : ℕ) := decisions b + 1 + (2*(keyWidth b+1)+1)

theorem marked_bounds (v : State b) (hv : Good v) :
    4*((encodeKey v).length+1) ≤ transfers b ∧
    tagChecks (payload v)+2+(2*((encodeKey v).length+1)+1) ≤ insertTests b := by
  have key := key_length v hv
  have hn := hv.2.1
  have hm := hv.2.2.1
  have tags : tagChecks (payload v)+2 ≤ decisions b+1 := by
    change v.1+1+(v.2.1+1)+2 ≤ 6*b+3+1
    omega
  unfold transfers insertTests
  constructor <;> omega

theorem place_bound {R : Type} (u : State b) (hu : Good u)
    (xs : Rows (State b) R) (good : Sound xs) :
    let a := place b (encodeKey u) (pack (xs.map Prod.fst))
    a.traffic ≤ (probes u xs + 1) * transfers b ∧
    a.control ≤ (probes u xs + 1) * insertTests b := by
  induction xs with
  | nil =>
    have key := key_length u hu
    simp only [List.map_nil,pack,place_stop,List.length_cons,probes,one_mul,
      transfers,insertTests,decisions]
    constructor <;> omega
  | cons p ps ih =>
    obtain ⟨v,x⟩ := p
    obtain ⟨bits,tests⟩ := marked_bounds v (good (v,x) (by simp))
    obtain ⟨tb,tc⟩ := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    have last : 1 ≤ insertTests b := by unfold insertTests; omega
    by_cases e : u = v
    · simp only [List.map_cons,pack,place_row,equalKey_iff,probes,if_pos e,Nat.succ_mul,
        one_mul]
      constructor <;> omega
    · simp only [List.map_cons,pack,place_row,equalKey_iff,probes,if_neg e,Nat.succ_mul]
      rw [Nat.succ_mul] at tb tc
      constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.marked_bounds
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_bound
