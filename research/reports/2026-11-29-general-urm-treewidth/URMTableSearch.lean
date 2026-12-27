import URMTableBuffer
import URMTableProbe
import URMProducerTable

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon
variable {b : ℕ}

/-- Save each bit as it is compared. The next step sees only the
restored query, the unread tape and the extended scratch stack. -/
def seek (b : ℕ) : List Bool → List Bool → Tally (List Bool) → Tally (List Bool)
  | key, [], held => putBack held (dropQuery key [])
  | key, false::xs, held => putBack held (installQuery key xs)
  | key, true::xs, held =>
    let z := probeRecord b key xs held
    if z.hit then putBack z.held (dropQuery z.key z.rest)
    else seek b z.key z.rest z.held
termination_by _ xs _ => xs.length
decreasing_by exact probe_shorter b key xs held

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
        have small : (probeRecord b key xs held).rest.length ≤ n :=
          Nat.le_of_lt_succ ((probe_shorter b key xs held).trans_le le)
        simp only [seek,probe_under]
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
      let c := 3*d+m+3
      if test.value then ⟨true::(encodeKey v ++ tail),test.gates,4*d+4*m+4*q,c+3*(q+1)+1⟩
      else
        let t := place b (encodeKey u) tail
        ⟨true::(encodeKey v ++ t.value),t.gates+test.gates,t.traffic+(4*d+4*m),t.control+c⟩ := by
  have cmp : compareBits (encodeKey u) (encodeKey v) = equalKey u v := rfl
  rw [place_start,seek,probeRecord_key]
  simp only [probeSpec,cmp]
  split
  · simp only [prependSaved,putBack,dropQuery_eq,shiftBits_eq,List.append_nil,
      List.reverse_reverse,List.reverse_nil,List.nil_append,List.cons_append,
      List.length_reverse,List.length_cons,List.length_nil]
    congr 1 <;> omega
  · rw [seek_eq,place_start]
    simp only [prependSaved,List.append_nil,List.reverse_reverse,
      List.reverse_nil,List.nil_append,List.cons_append,List.length_reverse,List.length_cons,
      List.length_nil]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.seek_under
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.seek_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_row
