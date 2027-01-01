import URMHeaderPrefix

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Sequential.Serial.Ribbon
open Returns (Head)
open Sequential.Serial.Ribbon.Spindle (turn_eq)
open Sequential.Serial.Ribbon.Spindle.ForkStep (turn_max)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (transfer transfer_eq)
open KeyBits (tag tag_length)

def collect (x : Head) (h u : List Bool) :=
  roll x ⟨[],h⟩ ⟨[],u⟩ 0

/-- Use the exhausted second head for the binary word. No assumption
on either scratch free side is needed, even for the last turn. -/
def convert (x : Head) (h u : List Bool) : File :=
  let v := collect x h u
  let r := transfer v.saved v.spare
  ⟨v.input,r.dst,r.src,v.paid+r.work⟩

def fee (q : ℕ) := bill q + (5*(Nat.log 2 q+1)+1)

theorem fee_le (q : ℕ) : fee q ≤ 21*q+16 := by
  have a := bill_le q
  have b := Nat.log_le_self 2 q
  unfold fee
  omega

theorem collect_eq (q : ℕ) (s f h u : List Bool) :
    let x : Head := ⟨tag q s,f⟩
    let z := collect x h u
    let v := Nat.log 2 q+1
    z.input.live = s ∧ z.spare.live = [] ∧ z.saved.live = (Setup.word q).live.reverse ∧
      z.paid = bill q ∧ Spindle.cells z.input = Spindle.cells x ∧
      Spindle.cells z.spare = max h.length (q/2+1) ∧ Spindle.cells z.saved = max u.length v := by
  obtain ⟨a,b,c,d,e,i⟩ := roll_eq q s ⟨tag q s,f⟩ ⟨[],h⟩ ⟨[],u⟩ 0 rfl
  obtain ⟨l,m⟩ := save_size q ⟨[],u⟩
  simp only [Spindle.cells,List.length_nil,add_zero,zero_add] at i m
  rw [List.append_nil] at l
  exact ⟨a,b,(congrArg Head.live c).trans l,d.trans (zero_add _),e,i,(congrArg Spindle.cells c).trans m⟩

theorem convert_eq (q : ℕ) (s f h u : List Bool) :
    let z := convert ⟨tag q s,f⟩ h u
    let v := Nat.log 2 q+1
    z.input.live = s ∧ z.input.free.length = q+1+f.length ∧
      z.spare.live = (Setup.word q).live ∧ z.saved.live = [] ∧ z.paid = fee q ∧
      Spindle.cells z.spare = max (max h.length (q/2+1)) v ∧ Spindle.cells z.saved = max u.length v := by
  let r := collect ⟨tag q s,f⟩ h u
  obtain ⟨a,b,c,d,e,i,j⟩ := collect_eq q s f h u
  have len : r.saved.live.length = Nat.log 2 q+1 := by
    simp only [r,c,Setup.word,List.length_reverse,List.length_ofFn]
  have spent : r.input.free.length = q+1+f.length := by
    simp only [Spindle.cells,a,tag_length] at e
    unfold r
    omega
  obtain ⟨empty,word,work,same,_⟩ := turn_eq r.saved r.spare
  have cap := turn_max r.saved r.spare
  rw [len] at work cap
  have blank : r.spare.live = [] := b
  rw [blank,List.length_nil,zero_add] at cap
  rw [blank,List.append_nil,show r.saved.live = (Setup.word q).live.reverse from c,
    List.reverse_reverse] at word
  unfold convert
  simp only [transfer_eq]
  refine ⟨a,spent,word,empty,?_,cap.trans ?_,same.trans j⟩
  · exact congrArg₂ Nat.add d work
  · exact congrArg (fun k => max k (Nat.log 2 q+1)) i

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.fee_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.collect_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.convert_eq
