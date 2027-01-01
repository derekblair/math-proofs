import URMMillReturn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

variable {d : ℕ}

/-- The specification threads the carries of two full-width
ripple circuits independently. Only their low outputs are kept. -/
def digitsOut (b h l : Bool) (x z : Bus d) : Bus d :=
  (ripple d (ripple d z z h).value.1 (mask d b x).value l).value.1

theorem digits_next (b h l : Bool) (x z : Bus (d+1)) :
    let c := column b h l (x 0) (z 0)
    List.ofFn (digitsOut b h l x z) = c.1 ::
      List.ofFn (digitsOut b c.2.1 c.2.2 (fun i : Fin d => x i.succ)
        (fun i => z i.succ)) := by
  simp only [digitsOut,List.ofFn_succ,ripple,mask,Fin.cases_zero,Fin.cases_succ,column]

theorem row_path (bs : List Bool) (b h l : Bool) (x z : Bus d) (us vs : List Bool) :
    Segment (.row b h l) ⟨[],bs,List.ofFn x,List.ofFn z,us,vs⟩ (d+1) (21*d+1)
      .back ⟨[],bs,[],[],(List.ofFn x).reverse ++ us,
        (List.ofFn (digitsOut b h l x z)).reverse ++ vs⟩ := by
  induction d generalizing h l us vs with
  | zero =>
    simp only [List.ofFn_zero,List.reverse_nil,List.nil_append,mul_zero,zero_add]
    exact single fun f => ⟨f,rfl⟩
  | succ d ih =>
    let a := fun i : Fin d => x i.succ
    let t := fun i : Fin d => z i.succ
    let c := column b h l (x 0) (z 0)
    have step : Segment (.row b h l) ⟨[],bs,x 0::List.ofFn a,z 0::List.ofFn t,us,vs⟩
        1 21 (.row b c.2.1 c.2.2) ⟨[],bs,List.ofFn a,List.ofFn t,x 0::us,c.1::vs⟩ :=
      single fun f => ⟨{f with base := x 0::f.base, acc := z 0::f.acc,
        saved := f.saved.tail, out := f.out.tail},rfl⟩
    rw [digits_next]
    simp only [List.ofFn_succ,List.reverse_cons,List.append_assoc,List.singleton_append]
    have nextRow := ih (h:=c.2.1) (l:=c.2.2) (x:=a) (z:=t) (us:=x 0::us) (vs:=c.1::vs)
    exact (step.join nextRow).count (by omega) (by omega)

/-- One high-first digit, including dispatch, both stops and
restoration of the multiplicand alongside the next accumulator. -/
theorem digit_path (bs : List Bool) (b : Bool) (x z : Bus d) :
    Segment .pick (ready (b::bs) x z) (2*d+3) (31*d+5)
      .pick (ready bs x (digitStep b x z)) := by
  have first : Segment .pick (ready (b::bs) x z) 1 3
      (.row b false false) (ready bs x z) :=
    single fun f => ⟨{f with digits := b::f.digits},rfl⟩
  have row := row_path bs b false false x z [] []
  simp only [List.append_nil] at row
  have done := restore_path bs x (digitsOut b false false x z)
  exact ((first.join row).join done).count (by omega) (by omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.digits_next
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.row_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.digit_path
