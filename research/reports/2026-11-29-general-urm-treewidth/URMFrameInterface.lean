import URMFrameBounds

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits KeyBits.Canon Linker.Template
variable {b : ℕ}

/-- A specification at the typed interface. Parsing the resulting
key into dependent fields is separate from the bit transfer. -/
def observe (b : ℕ) (z : Read) : Readout (Payload b) :=
  let p := (payloadField b).read z.key
  ⟨p.value,z.rest,p.reads⟩

theorem read_payload (p : Payload b) (l : p.privateCount ≤ 3*b) (r : p.edgeCount ≤ 3*b)
    (tail : List Bool) :
    let w := (payloadField b).write p
    read (marks b) (w ++ tail) = ⟨w,w,tail,fee p⟩ := by
  have h := read_eq l r (List.ofFn p.bits) tail List.length_ofFn
  rw [List.length_ofFn] at h
  exact h

theorem read_key (a : Program.State b) (h : Good (labelOf a)) (tail : List Bool) :
    read (marks b) (encodeKey a ++ tail) =
      ⟨encodeKey a,encodeKey a,tail,rowCost a⟩ :=
  read_payload (payload a) h.2.1 h.2.2.1 tail

theorem observe_key (a : Program.State b) (h : Good (labelOf a)) (tail : List Bool) :
    observe b (read (marks b) (encodeKey a ++ tail)) =
      (Raw.fetch b (encodeKey a ++ tail)).value := by
  have e := TableTape.fetch_key a []
  rw [List.append_nil] at e
  simp only [read_key a h,observe,e,Raw.fetch_key a h]

theorem relay_key (a : Program.State b) (h : Good a) (tail : List Bool) :
    let z := read (marks b) (encodeKey a ++ tail)
    (observe b z,z.copy) =
      ((Raw.relay b (encodeKey a ++ tail)).1.value,(Raw.relay b (encodeKey a ++ tail)).2) := by
  have g := Child.label_good a h
  simp only [observe_key a g,Raw.relay_key a h]
  rw [read_key a g]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.read_payload
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.read_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.observe_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.relay_key
