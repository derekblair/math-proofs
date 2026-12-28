import URMDispatchPorts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
open KeyBits KeyBits.Canon Sequential
variable {b : ℕ}

def decodePayload (b u v : ℕ) (xs : List Bool) : Payload b := ⟨u,v,ports xs⟩

/-- Reference reader for the agreement proof. -/
def buffered (b : ℕ) (xs : List Bool) : Meter (Readout (Payload b)) :=
  let d := depth b
  let h := probeWidth b
  let a := unary increment (digits d 0) xs
  let z := unary (extend (digits h (1+3*d))) (digits d 0,digits h (b*(2+d))) a.value.rest
  let t := fixed z.value.value.2 z.value.rest
  let p := decodePayload b (number d a.value.value) (number d z.value.value.1) t.value.value
  ⟨⟨p,t.value.rest,a.value.reads+(z.value.reads+t.value.reads)⟩,
    a.gates+z.gates+t.gates,t.tests⟩

/-- Branch on the two registers before consuming the fixed part.
Keep branch tests outside the earlier arithmetic and carry counts. -/
def routeRow (b : ℕ) (xs : List Bool) : Dispatch.RowResult b × ℕ :=
  let d := depth b
  let a := unary increment (digits d 0) xs
  let z := unary (extend (WidthBank.stride b).1) (digits d 0,(WidthBank.start b).1) a.value.rest
  let r := Dispatch.send (Dispatch.direct b) a.value.value z.value.value.1 z.value.value.2 z.value.rest
  let t := r.1
  (⟨⟨t.value.value,t.value.rest,a.value.reads+(z.value.reads+t.value.reads)⟩,
    a.gates+z.gates+t.gates,t.tests⟩,r.2)

theorem routeRow_eq (b : ℕ) (xs : List Bool) :
    routeRow b xs = (buffered b xs,2*depth b) := by
  simp only [routeRow,WidthBank.start_eq,WidthBank.stride_eq,Dispatch.direct_eq,buffered,decodePayload]

def fetch (b : ℕ) (xs : List Bool) : Meter (Readout (Payload b)) := (routeRow b xs).1

theorem fetch_buffered (b : ℕ) (xs : List Bool) : fetch b xs = buffered b xs := by
  rw [fetch,routeRow_eq]

theorem fetch_shorter (b : ℕ) (xs : List Bool) :
    (fetch b xs).value.rest.length < (true::xs).length := by
  rw [fetch_buffered]
  let d := depth b
  let h := probeWidth b
  let a := unary increment (digits d 0) xs
  let step := extend (d := d) (digits h (1+3*d))
  let init := (digits d 0,digits h (b*(2+d)))
  let z := unary step init a.value.rest
  exact Nat.lt_succ_of_le ((fixed_le z.value.value.2 z.value.rest).trans
    ((unary_le step init a.value.rest).trans (unary_le increment (digits d 0) xs)))

/-- The payload bits and tail are unrestricted. Only the two
dimensions must obey the producer's bounds. -/
theorem fetch_eq {u v : ℕ} (hu : u ≤ 3*b) (hv : v ≤ 3*b)
    (x : Bus (rowWidth b u v)) (tail : List Bool) :
    fetch b (tag u (tag v (List.ofFn x)) ++ tail) =
      ⟨⟨⟨u,v,x⟩,tail,u+1+(v+1+rowWidth b u v)⟩,
        5*depth b*(u+v)+5*probeWidth b*(v+rowWidth b u v+1),rowWidth b u v+1⟩ := by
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
  simp only [fetch_buffered,buffered,first_eq u left,second,fixed_bus x tail fit,number_digits _ _ left,
    number_digits _ _ right]
  simp only [decodePayload,ports_eq]
  congr 1 <;> ring

def gates (u : State b) := 5*depth b*(u.1+u.2.1)+widthGates u
def carries (u : State b) := rowWidth b u.1 u.2.1+1

/-- A raw row may have a noncanonical name order. Its canonical
label supplies the bounds without changing the dimensions. -/
theorem fetch_key (u : State b) (good : Good (labelOf u)) (tail : List Bool) :
    fetch b (encodeKey u ++ tail) =
      ⟨⟨payload u,tail,(encodeKey u).length⟩,gates u,carries u⟩ := by
  have hu : u.1 ≤ 3*b := good.2.1
  have hv : u.2.1 ≤ 3*b := good.2.2.1
  simp only [encodeKey,tag_length,List.length_ofFn]
  exact fetch_eq hu hv ((rowField b u.1 u.2.1).bits u.2.2) tail

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.routeRow_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fetch_buffered
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fetch_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fetch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fetch_key
