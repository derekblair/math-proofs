import URMTableRawFetch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
open KeyBits KeyBits.Canon Sequential
variable {α : Type} {b : ℕ}

/-- Save a one in the same transition that increments the word.
The continuation starts with the delimiter of a complete tag.
No output loop runs over the decoded number. -/
def saveBit (step : α → Output α) (a : α × (List Bool → List Bool)) :
    Output (α × (List Bool → List Bool)) :=
  let y := step a.1
  ⟨(y.value,fun tail => true::a.2 tail),y.gates⟩

theorem saved (step : α → Output α) (a : α) (k n : ℕ) (xs tail : List Bool) :
    unary (saveBit step) (a,tag k) (tag n xs ++ tail) =
      let z := unary step a (tag n xs ++ tail)
      ⟨⟨(z.value.value,tag (k+n)),z.value.rest,z.value.reads⟩,z.gates⟩ := by
  induction n generalizing a k with
  | zero => rfl
  | succ n ih =>
    have next : k+1+n = k+n.succ := by omega
    have h := ih (a := (step a).value) (k := k+1)
    rw [next] at h
    have push : saveBit step (a,tag k) = ⟨((step a).value,tag (k+1)),(step a).gates⟩ := rfl
    simp only [tag,List.cons_append,unary,push,h]

/-- Return both the usual readout and the bits for the opposite
stack. Only complete producer records use the copied delimiters. -/
def bufferedRelay (b : ℕ) (xs : List Bool) : Meter (Readout (Payload b)) × List Bool :=
  let d := depth b
  let h := probeWidth b
  let a := unary (saveBit increment) (digits d 0,tag 0) xs
  let z := unary (saveBit (extend (digits h (1+3*d))))
    ((digits d 0,digits h (b*(2+d))),tag 0) a.value.rest
  let t := fixed z.value.value.1.2 z.value.rest
  let p := decodePayload b (number d a.value.value.1) (number d z.value.value.1.1) t.value.value
  (⟨⟨p,t.value.rest,a.value.reads+(z.value.reads+t.value.reads)⟩,
    a.gates+z.gates+t.gates,t.tests⟩,a.value.value.2 (z.value.value.2 t.value.value))

/-- A selected lane writer and a second output to the opposite
stack share one countdown, including its terminating test. -/
def routeRelay (b : ℕ) (xs : List Bool) : (Dispatch.RowResult b × List Bool) × ℕ :=
  let d := depth b
  let a := unary (saveBit increment) (digits d 0,tag 0) xs
  let z := unary (saveBit (extend (WidthBank.stride b).1))
    ((digits d 0,(WidthBank.start b).1),tag 0) a.value.rest
  let r := Dispatch.send (Dispatch.copying b) a.value.value.1 z.value.value.1.1
    z.value.value.1.2 z.value.rest
  let t := r.1.1
  ((⟨⟨t.value.value,t.value.rest,a.value.reads+(z.value.reads+t.value.reads)⟩,
    a.gates+z.gates+t.gates,t.tests⟩,a.value.value.2 (z.value.value.2 r.1.2)),r.2)

theorem routeRelay_eq (b : ℕ) (xs : List Bool) :
    routeRelay b xs = (bufferedRelay b xs,2*depth b) := by
  simp only [routeRelay,WidthBank.start_eq,WidthBank.stride_eq,Dispatch.copying_eq,
    Dispatch.direct_eq,bufferedRelay,decodePayload]

def relay (b : ℕ) (xs : List Bool) : Meter (Readout (Payload b)) × List Bool :=
  (routeRelay b xs).1

theorem relay_buffered (b : ℕ) (xs : List Bool) : relay b xs = bufferedRelay b xs := by
  rw [relay,routeRelay_eq]

theorem relay_eq {u v : ℕ} (hu : u ≤ 3*b) (hv : v ≤ 3*b)
    (x : Bus (rowWidth b u v)) (tail : List Bool) :
    let bits := tag u (tag v (List.ofFn x))
    relay b (bits ++ tail) = (fetch b (bits ++ tail),bits) := by
  have cap := capacity b
  have left : u < 2^depth b := by omega
  have right : v < 2^depth b := by omega
  have size := frame_length hu hv
  have room : keyWidth b < 2^probeWidth b :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have fit : rowWidth b u v < 2^probeWidth b := by omega
  have second := second_eq v (b*(2+depth b)) (1+3*depth b) right
    (h := probeWidth b) (by rw [← rowWidth_affine hu hv]; exact fit) (List.ofFn x) tail
  rw [← rowWidth_affine hu hv] at second
  simp only [relay_buffered,bufferedRelay,fetch_buffered,buffered,saved,first_eq u left,second,fixed_bus x tail fit,zero_add]

theorem relay_key (u : State b) (good : Good u) (tail : List Bool) :
    relay b (encodeKey u ++ tail) = (fetch b (encodeKey u ++ tail),encodeKey u) :=
  relay_eq good.2.1 good.2.2.1 ((rowField b u.1 u.2.1).bits u.2.2) tail

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.saved
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.routeRelay_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.relay_buffered
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.relay_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.relay_key
