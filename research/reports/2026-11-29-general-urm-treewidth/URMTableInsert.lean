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

/-- Two tests per moved record bit, three per paired query bit.
The extra position per search pays for setup and termination. -/
def insertTests (b : ℕ) := decisions b + 1 + (5*(keyWidth b+1)+1)

theorem probe_budget (v : State b) (hv : Good v) (q : ℕ) :
    let d := (encodeKey v).length+1
    let m := min q (encodeKey v).length
    4*d+4*m ≤ transfers b ∧
    tagChecks (payload v)+2+(2*d+1)+3*(m+1) ≤ insertTests b := by
  have key := key_length v hv
  have hn := hv.2.1
  have hm := hv.2.2.1
  have tags : tagChecks (payload v)+2 ≤ decisions b+1 := by
    change v.1+1+(v.2.1+1)+2 ≤ 6*b+3+1
    omega
  unfold transfers insertTests
  constructor <;> omega

theorem marked_bounds (v : State b) (hv : Good v) :
    4*((encodeKey v).length+1) ≤ transfers b ∧
    tagChecks (payload v)+2+(2*((encodeKey v).length+1)+1) ≤ insertTests b := by
  obtain ⟨bits,tests⟩ := probe_budget v hv 0
  constructor <;> omega

theorem hit_budget (u : State b) (hu : Good u) :
    4*(encodeKey u).length ≤ transfers b ∧
    3*((encodeKey u).length+1)+1 ≤ insertTests b := by
  have key := key_length u hu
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
    obtain ⟨bits,tests⟩ := probe_budget v (good (v,x) (by simp)) (encodeKey u).length
    obtain ⟨tb,tc⟩ := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    obtain ⟨lastBits,lastTests⟩ := hit_budget u hu
    by_cases e : u = v
    · simp only [List.map_cons,pack,place_row,equalKey_iff,probes,if_pos e,Nat.succ_mul,
        one_mul]
      constructor <;> omega
    · simp only [List.map_cons,pack,place_row,equalKey_iff,probes,if_neg e,Nat.succ_mul]
      rw [Nat.succ_mul] at tb tc
      constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probe_budget
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.marked_bounds
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.hit_budget
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_bound
