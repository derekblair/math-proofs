import URMTableCost
import URMProducerTable

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Template Linker.Producer Sequential URMChoice
variable {b : ℕ}

/-- Insert a rendered key into a marked table. On equality the entire
remaining tape is shared. On a miss rewrite just the skipped record.
At a stop the new record goes before the existing stop and suffix. -/
def place (b : ℕ) (keyBits : List Bool) : List Bool → Tally (List Bool)
  | [] => ⟨[],0,0,0⟩
  | false::xs =>
    let w := emit (false::xs) (true::keyBits)
    ⟨w.1,0,w.2+1,1⟩
  | true::xs =>
    let h := (payloadField b).read xs
    let body := (payloadField b).write h.value
    let test := compareBits keyBits body
    if test.value then
      ⟨true::xs,test.gates,h.reads+1,tagChecks h.value+2⟩
    else
      let t := place b keyBits h.rest
      let w := emit t.value (true::body)
      ⟨w.1,t.gates+test.gates,t.traffic+(h.reads+1+w.2),t.control+(tagChecks h.value+2)⟩
termination_by xs => xs.length
decreasing_by exact fetch_shorter b xs

theorem place_row (u v : State b) (tail : List Bool) :
    place b (encodeKey u) (true::(encodeKey v ++ tail)) =
      let test := equalKey u v
      let d := (encodeKey v).length+1
      let c := tagChecks (payload v)+2
      if test.value then ⟨true::(encodeKey v ++ tail),test.gates,d,c⟩
      else
        let t := place b (encodeKey u) tail
        ⟨true::(encodeKey v ++ t.value),t.gates+test.gates,t.traffic+(d+d),t.control+c⟩ := by
  have enc : (payloadField b).write (payload v) = encodeKey v := rfl
  have cmp : compareBits (encodeKey u) (encodeKey v) = equalKey u v := rfl
  rw [place,fetch_key]
  simp only [enc,cmp,emit_spec,List.cons_append,List.length_cons]

/-- The arbitrary trailing bits need never be read or copied. Both
the output order and the exact comparison gate count are preserved. -/
theorem place_eq (u : State b) (xs : List (State b)) (tail : List Bool) :
    let a := place b (encodeKey u) (pack xs ++ tail)
    a.value = pack (remember u xs).value ++ tail ∧ a.gates = (remember u xs).gates := by
  induction xs with
  | nil => simp only [pack,List.cons_append,List.nil_append,place,emit_spec,remember,
      List.append_assoc] <;> exact ⟨rfl,rfl⟩
  | cons v xs ih =>
    obtain ⟨bits,gates⟩ := ih
    by_cases h : (equalKey u v).value = true
    · simp only [pack,List.cons_append,List.append_assoc,place_row,remember,if_pos h] <;> exact ⟨rfl,rfl⟩
    · simp only [pack,List.cons_append,List.append_assoc,place_row,remember,if_neg h,
        bits,gates] <;> exact ⟨rfl,rfl⟩

/-- A comparison adds one decision to the continuation and tag
tests of a read. A final miss uses one stop and one marked write. -/
def insertTests (b : ℕ) := decisions b + 1

theorem marked_bounds (v : State b) (hv : Good v) :
    (encodeKey v).length+1 + ((encodeKey v).length+1) ≤ transfers b ∧
    tagChecks (payload v)+2 ≤ insertTests b := by
  have key := key_length v hv
  have hn := hv.2.1
  have hm := hv.2.2.1
  unfold transfers insertTests decisions
  change _ ∧ v.1+1+(v.2.1+1)+2 ≤ 6*b+3+1
  constructor <;> omega

theorem place_bound {R : Type} (u : State b) (hu : Good u)
    (xs : Rows (State b) R) (good : Sound xs) :
    let a := place b (encodeKey u) (pack (xs.map Prod.fst))
    a.traffic ≤ (probes u xs + 1) * transfers b ∧
    a.control ≤ (probes u xs + 1) * insertTests b := by
  induction xs with
  | nil =>
    have key := key_length u hu
    simp only [List.map_nil,pack,place,emit_spec,List.length_cons,probes,one_mul,
      transfers,insertTests,decisions]
    constructor <;> omega
  | cons p ps ih =>
    obtain ⟨v,x⟩ := p
    obtain ⟨bits,tests⟩ := marked_bounds v (good (v,x) (by simp))
    obtain ⟨tb,tc⟩ := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    by_cases e : u = v
    · simp only [List.map_cons,pack,place_row,equalKey_iff,probes,if_pos e,Nat.succ_mul,
        one_mul]
      constructor <;> omega
    · simp only [List.map_cons,pack,place_row,equalKey_iff,probes,if_neg e,Nat.succ_mul]
      rw [Nat.succ_mul] at tb tc
      constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.marked_bounds
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_bound
