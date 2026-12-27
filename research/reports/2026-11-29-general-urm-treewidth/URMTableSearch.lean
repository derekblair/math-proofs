import URMTableBuffer
import URMProducerTable

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Template Sequential
variable {b : ℕ}

/-- Save the entire fetched record even on a hit. Only the restored
query returned by the comparator is available to the next step. -/
def seek (b : ℕ) : List Bool → List Bool → Tally (List Bool) → Tally (List Bool)
  | key, [], held => putBack held (dropQuery key [])
  | key, false::xs, held => putBack held (installQuery key xs)
  | key, true::xs, held =>
    let h := (payloadField b).read xs
    let body := (payloadField b).write h.value
    let test := testQuery key body
    let a := saveRecord held (true::body) test.gates (h.reads+1+test.traffic)
      (tagChecks h.value+2+test.control)
    if test.value.1 then putBack a (dropQuery test.value.2 h.rest)
    else seek b test.value.2 h.rest a
termination_by _ xs _ => xs.length
decreasing_by exact fetch_shorter b xs

theorem seek_under (b : ℕ) (key : List Bool) (older : Tally (List Bool)) (n : ℕ)
    (xs : List Bool) (le : xs.length ≤ n) (held : Tally (List Bool)) :
    seek b key xs (under older held) = prependSaved older (seek b key xs held) := by
  induction n generalizing key xs held with
  | zero =>
    cases xs with
    | nil => simp only [seek,pop_under]
    | cons x xs => simp at le
  | succ n ih =>
    cases xs with
    | nil => simp only [seek,pop_under]
    | cons x xs =>
      cases x with
      | false => simp only [seek,pop_under]
      | true =>
        have small : ((payloadField b).read xs).rest.length ≤ n :=
          Nat.le_of_lt_succ ((fetch_shorter b xs).trans_le le)
        simp only [seek,save_under]
        split
        · exact pop_under _ _ _
        · apply ih
          exact small

def place (b : ℕ) (key xs : List Bool) :=
  let z := stageQuery key
  seek b z.value xs ⟨[],0,z.traffic,z.control⟩

theorem seek_eq (b : ℕ) (key xs : List Bool) (held : Tally (List Bool)) :
    seek b key xs held = prependSaved held (seek b key xs ⟨[],0,0,0⟩) := by
  have h := seek_under b key held xs.length xs le_rfl ⟨[],0,0,0⟩
  simpa only [under,List.nil_append,add_zero] using h

/-- The setup is paid once, independent of the number of probes. -/
theorem place_start (b : ℕ) (key xs : List Bool) :
    place b key xs = prependSaved ⟨[],0,3*key.length,2*(key.length+1)⟩
      (seek b key xs ⟨[],0,0,0⟩) := by
  simp only [place,stageQuery_eq]
  exact seek_eq _ _ _ _

theorem place_stop (b : ℕ) (key tail : List Bool) :
    place b key (false::tail) =
      ⟨true::(key ++ (false::tail)),0,7*key.length+3,4*(key.length+1)+2⟩ := by
  simp only [place,stageQuery_eq,seek,installQuery_eq,putBack,shiftBits]
  congr 1 <;> omega

/-- The table moves a marked record, the query just the paired bits.
On a hit pay for staging and discarding the entire query and the
last scratch test. Otherwise the suffix price includes setup. -/
theorem place_row (u v : State b) (tail : List Bool) :
    place b (encodeKey u) (true::(encodeKey v ++ tail)) =
      let test := equalKey u v
      let d := (encodeKey v).length+1
      let q := (encodeKey u).length
      let m := min q (encodeKey v).length
      let c := tagChecks (payload v)+2+(2*d+1)+3*(m+1)
      if test.value then ⟨true::(encodeKey v ++ tail),test.gates,4*d+4*m+4*q,c+3*(q+1)+1⟩
      else
        let t := place b (encodeKey u) tail
        ⟨true::(encodeKey v ++ t.value),t.gates+test.gates,t.traffic+(4*d+4*m),t.control+c⟩ := by
  have enc : (payloadField b).write (payload v) = encodeKey v := rfl
  have cmp : compareBits (encodeKey u) (encodeKey v) = equalKey u v := rfl
  rw [place_start,seek,fetch_key]
  simp only [enc,testQuery_eq,cmp]
  split
  · simp only [prependSaved,putBack,dropQuery_eq,saveRecord,shiftBits_eq,List.append_nil,
      List.reverse_reverse,List.reverse_nil,List.nil_append,List.cons_append,
      List.length_reverse,List.length_cons,List.length_nil]
    congr 1 <;> omega
  · rw [seek_eq,place_start]
    simp only [prependSaved,saveRecord,shiftBits_eq,List.append_nil,List.reverse_reverse,
      List.reverse_nil,List.nil_append,List.cons_append,List.length_reverse,List.length_cons,
      List.length_nil]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.seek_under
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.seek_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_row
