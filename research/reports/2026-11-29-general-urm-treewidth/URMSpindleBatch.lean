import URMSpindleCycle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- Every row mark drives one physical pass, even at width zero. -/
def rows : List Bool → List Bool → Pack → Head × Pack
  | [], f, v => (⟨[],f⟩,{v with work := v.work+1})
  | b::bs, f, v => rows bs (b::f) (cycle v)

def batch (r : Head) (v : Pack) := rows r.live r.free v

theorem batch_step (r : Head) (v : Pack) :
    batch r v =
      match getBit r with
      | none => (r,{v with work := v.work+1})
      | some (_,q) => batch q (cycle v) := by
  obtain ⟨bs,f⟩ := r
  cases bs <;> rfl

theorem batch_spec (r : Head) {v : Pack} {d : ℕ} {h : Cursor} {xs : List Bool}
    (ok : linked v d h xs) :
    let z := batch r v
    let x := HeadTape.draw (r.live.length*d) h
    z.1.live = [] ∧ cells z.1 = cells r ∧
      linked z.2 d x.2 ((List.ofFn x.1).reverse ++ xs) ∧
      z.2.work ≤ v.work+r.live.length*(22*d+6)+1 ∧
      size z.2 ≤ size v+r.live.length*(5*d) := by
  obtain ⟨bs,f⟩ := r
  induction bs generalizing f v h xs with
  | nil =>
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · simpa only [linked,batch,rows,List.length_nil,zero_mul,HeadTape.draw,
        List.ofFn_zero,List.reverse_nil,List.nil_append] using ok
    · simp only [batch,rows,List.length_nil,zero_mul,add_zero] <;> exact le_rfl
    · simp only [batch,rows,size,List.length_nil,zero_mul,add_zero] <;> exact le_rfl
  | cons b bs ih =>
    obtain ⟨next,fee,room⟩ := cycle_spec ok
    obtain ⟨empty,space,more,paid,cap⟩ := ih (f := b::f) (v := cycle v)
      (h := (HeadTape.draw d h).2) (xs := (List.ofFn (HeadTape.draw d h).1).reverse ++ xs) next
    have n : (bs.length+1)*d = d+bs.length*d := by rw [Nat.succ_mul,add_comm]
    obtain ⟨bits,back⟩ := across d (bs.length*d) h
    simp only [List.length_cons,n,bits,back,List.reverse_append,List.append_assoc]
    refine ⟨empty,space.trans ?_,more,?_,?_⟩
    · simp only [cells,List.length_cons]
      omega
    · rw [Nat.succ_mul]
      change (batch ⟨bs,b::f⟩ (cycle v)).2.work ≤ _
      omega
    · rw [Nat.succ_mul]
      change size (batch ⟨bs,b::f⟩ (cycle v)).2 ≤ _
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.batch_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.batch_spec
