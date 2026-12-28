import URMSpindleRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
variable {m : ℕ}

structure Pending where
  required : List Bool
  allowed : List Bool
  yes : List Bool
  no : List Bool
  oldQ : List Bool
  oldD : List Bool

/-- Prepare two tapes for the probe while retaining separate
copies of the four words used in the subsequent switches. -/
def stageMasks (a q d : List Bool) : Pending :=
  let i := duplicate a
  let j := duplicate q
  let k := duplicate d
  let h := duplicate j.kept
  let u := zipPass (fun bit v => v || bit) 1 i.kept j.made
  let v := zipPass (fun bit w => w && !bit) 2 i.made k.made
  let w := duplicate v.bits
  ⟨h.made,w.made,u.bits,w.kept,h.kept,k.kept⟩

theorem stageMasks_eq (a q d : Bus m) :
    stageMasks (List.ofFn a) (List.ofFn q) (List.ofFn d) =
      ⟨List.ofFn q,List.ofFn (Pulse.clearAt a d),
        List.ofFn (Pulse.setAt a q),List.ofFn (Pulse.clearAt a d),
        List.ofFn q,List.ofFn d⟩ := by
  simp only [stageMasks,duplicate_eq,zipPass_eq,Pulse.setAt,Pulse.clearAt]

def commitMasks (u : Pending) (take : Bool) : List Bool × List Bool :=
  ((Serial.choose take u.yes u.oldQ).bits,(Serial.choose take u.oldD u.no).bits)

theorem commitMasks_eq (a q d : Bus m) (take : Bool) :
    commitMasks (stageMasks (List.ofFn a) (List.ofFn q) (List.ofFn d)) take =
      (List.ofFn (Pulse.update a take q d (Pulse.clearAt a d)).value.1,
       List.ofFn (Pulse.update a take q d (Pulse.clearAt a d)).value.2) := by
  rw [stageMasks_eq]
  simp only [commitMasks,Serial.choose_eq,Pulse.update]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.stageMasks_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.commitMasks_eq
