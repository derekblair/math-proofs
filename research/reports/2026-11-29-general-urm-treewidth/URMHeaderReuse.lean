import URMHeaderDigits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Sequential.Serial.Ribbon
open Returns (Head putBit)
open KeyBits (tag tag_length)

theorem test (n : ℕ) (t : List Bool) : more (tag n t) = true ↔ n ≠ 0 := by
  cases n <;> simp [tag,more]

theorem retire_zero (x : Head) (s : List Bool) (h : x.live = tag 0 s) :
    (retire x).live = s ∧ Spindle.cells (retire x) = Spindle.cells x := by
  obtain ⟨l,f⟩ := x
  change l = tag 0 s at h
  subst l
  refine ⟨rfl,?_⟩
  simp only [tag,retire,Spindle.cells,List.length_cons]
  omega

/-- Name both tapes in their original order. The first quotient is
the largest one ever written on the second tape. Every subsequent
write on the first tape fits within the original unary field. -/
theorem roll_eq (n : ℕ) (s : List Bool) (x y a : Head) (p : ℕ)
    (hdr : x.live = tag n s) :
    let v := roll x y a p
    v.input.live = s ∧ v.spare.live = y.live ∧ v.saved = save n a ∧
      v.paid = p+bill n ∧ Spindle.cells v.input = Spindle.cells x ∧
      Spindle.cells v.spare = max (Spindle.cells y) (n/2+1+y.live.length) := by
  induction n using Nat.strong_induction_on generalizing s x y a p with
  | h n ih =>
    obtain ⟨l,f⟩ := x
    change l = tag n s at hdr
    subst l
    let x : Head := ⟨tag n s,f⟩
    let z := divide x y p
    let d := putBit z.odd a
    obtain ⟨_,bit,src,dst,fee,left,right⟩ := division n s f y p
    have decideNext : more z.dst.live = true ↔ n/2 ≠ 0 := by
      rw [show z.dst.live = tag (n/2) y.live from dst,test]
    by_cases last : n/2 = 0
    · have no : more z.dst.live ≠ true := fun yes => decideNext.mp yes last
      have clr := retire_zero z.dst y.live (by rw [← last]; exact dst)
      rw [roll_stop x y a p no]
      refine ⟨src,clr.1,?_,?_,left,clr.2.trans right⟩
      · rw [save_last n a last,bit]
      · change z.paid+5 = p+bill n
        rw [show z.paid = p+2+TableTape.WidthBank.passCost n from fee,bill,if_pos last]
        omega
    · obtain ⟨l₁,l₂,digits,paid,c₁,c₂⟩ :=
        ih (n/2) (by omega) y.live z.dst z.src d (z.paid+3) dst
      rw [roll_more x y a p (decideNext.mpr last)]
      refine ⟨l₂.trans src,l₁, digits.trans ?_, paid.trans ?_, c₂.trans ?_, c₁.trans right⟩
      · change save (n/2) (putBit (divide x y p).odd a) = save n a
        rw [save_more n a last,show (divide x y p).odd = decide (n%2 = 1) from bit]
      · rw [show z.paid = p+2+TableTape.WidthBank.passCost n from fee,bill n,if_neg last]
        omega
      · rw [show Spindle.cells z.src = Spindle.cells x from left,show z.src.live = s from src]
        simp only [x,Spindle.cells,tag_length]
        omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.test
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.retire_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.roll_eq
