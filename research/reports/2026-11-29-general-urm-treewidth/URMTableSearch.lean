import URMTableScratch
import URMProducerTable

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Template Sequential
variable {b : ℕ}

/-- Keep the unread part in place. A hit has already consumed its
record, so save it too. At the stop read a zero and write a fresh
zero below the new key. No skipped row is needed after the tail call. -/
def seek (b : ℕ) (key : List Bool) : List Bool → Tally (List Bool) → Tally (List Bool)
  | [], held => putBack held ⟨[],0,0,0⟩
  | false::xs, held =>
    let w := emit (false::xs) (true::key)
    putBack held ⟨w.1,0,w.2+2,1⟩
  | true::xs, held =>
    let h := (payloadField b).read xs
    let body := (payloadField b).write h.value
    let test := compareBits key body
    let a := saveRecord held (true::body) test.gates (h.reads+1) (tagChecks h.value+2)
    if test.value then putBack a ⟨h.rest,0,0,0⟩ else seek b key h.rest a
termination_by xs _ => xs.length
decreasing_by exact fetch_shorter b xs

theorem seek_under (b : ℕ) (key : List Bool) (older : Tally (List Bool)) (n : ℕ)
    (xs : List Bool) (le : xs.length ≤ n) (held : Tally (List Bool)) :
    seek b key xs (under older held) = prependSaved older (seek b key xs held) := by
  induction n generalizing xs held with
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

def place (b : ℕ) (key xs : List Bool) := seek b key xs ⟨[],0,0,0⟩

theorem seek_eq (b : ℕ) (key xs : List Bool) (held : Tally (List Bool)) :
    seek b key xs held = prependSaved held (place b key xs) := by
  have h := seek_under b key held xs.length xs le_rfl ⟨[],0,0,0⟩
  simpa only [under,List.nil_append,add_zero,place] using h

theorem place_stop (b : ℕ) (key tail : List Bool) :
    place b key (false::tail) =
      ⟨true::(key ++ (false::tail)),0,(key.length+1)+2,2⟩ := by
  simp only [place,seek,emit_spec,putBack,shiftBits,List.length_cons,List.cons_append,
    zero_add,mul_zero,add_zero] <;> rfl

/-- One marked fetch, one scratch write and the reverse pair of
transfers. The final empty-stack test is paid only once per search. -/
theorem place_row (u v : State b) (tail : List Bool) :
    place b (encodeKey u) (true::(encodeKey v ++ tail)) =
      let test := equalKey u v
      let d := (encodeKey v).length+1
      let c := tagChecks (payload v)+2+(2*d+1)
      if test.value then ⟨true::(encodeKey v ++ tail),test.gates,4*d,c+1⟩
      else
        let t := place b (encodeKey u) tail
        ⟨true::(encodeKey v ++ t.value),t.gates+test.gates,t.traffic+4*d,t.control+c⟩ := by
  have enc : (payloadField b).write (payload v) = encodeKey v := rfl
  have cmp : compareBits (encodeKey u) (encodeKey v) = equalKey u v := rfl
  rw [place,seek,fetch_key]
  simp only [enc,cmp]
  split
  · simp only [putBack,saveRecord,shiftBits_eq,List.append_nil,List.reverse_reverse,
      List.cons_append,List.length_reverse,List.length_cons]
    congr 1 <;> omega
  · rw [seek_eq]
    simp only [prependSaved,saveRecord,shiftBits_eq,List.append_nil,List.reverse_reverse,
      List.cons_append,List.length_reverse,List.length_cons]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.seek_under
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.seek_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_row
