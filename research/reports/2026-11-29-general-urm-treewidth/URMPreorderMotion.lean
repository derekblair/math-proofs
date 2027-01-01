import URMPreorderFile

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion
open Forest.Stream.Returns (Head getBit putBit)
open Forest.Stream.OperandTape (getWord vacate)
open Sequential.Serial.Ribbon.Spindle (cells)
variable {b d : ℕ}

/-- Charge exactly two units per physical movement, including
movement through an old free cell. No rule releases a tape. -/
inductive Path : Head → ℕ → Head → Prop where
  | idle (x : Head) : Path x 0 x
  | read (a : Bool) (xs f : List Bool) : Path ⟨a::xs,f⟩ 2 ⟨xs,a::f⟩
  | write (a : Bool) (x : Head) : Path x 2 (putBit a x)
  | chain {x y z : Head} {p q : ℕ} : Path x p y → Path y q z → Path x (p+q) z

theorem Path.grows {x y : Head} {p : ℕ} (h : Path x p y) : cells x ≤ cells y := by
  induction h with
  | idle => exact le_rfl
  | read => simp only [cells,List.length_cons] <;> omega
  | write => simp only [cells,putBit,List.length_cons,List.length_tail]; omega
  | chain _ _ a b => exact a.trans b

theorem push (xs l f : List Bool) :
    Path ⟨l,f⟩ (2*xs.length) ⟨xs.reverse ++ l,vacate xs f⟩ := by
  induction xs generalizing l f with
  | nil => exact .idle _
  | cons a xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,vacate,
      List.length_cons,show 2*(xs.length+1) = 2+2*xs.length by omega]
    exact .chain (.write a _) (ih (a::l) f.tail)

theorem pop (n : ℕ) (l f a : List Bool) (p : ℕ) :
    let z := getWord n l f a p
    ∃ k, Path ⟨l,f⟩ k z.pos ∧ z.cost = p+k := by
  induction n generalizing l f a p with
  | zero => exact ⟨0,.idle _,rfl⟩
  | succ n ih =>
    cases l with
    | nil => exact ⟨0,.idle _,rfl⟩
    | cons x l =>
      obtain ⟨k,h,c⟩ := ih l (x::f) (x::a) (p+2)
      exact ⟨2+k,.chain (.read x l f) h,c.trans (add_assoc _ _ _)⟩

theorem saving (r : Bank b d) (x : Head) : Path x (save r x).2 (save r x).1 := by
  obtain ⟨l,f⟩ := x
  rw [save_eq,← image_length r]
  exact push _ _ _

theorem restoring (b d : ℕ) (x : Head) :
    let z := restore b d x
    ∃ k, Path x k z.2.1 ∧ k ≤ z.2.2 := by
  obtain ⟨k,path,cost⟩ := pop (width b d) x.live x.free [] 0
  refine ⟨k,path,?_⟩
  simp only [restore,cost,zero_add]
  exact Nat.le_add_right _ _

theorem reading (d : ℕ) (h : Head) :
    ∃ p, Path h p (Preorder.name d h).2 ∧ p ≤ 2*d := by
  induction d generalizing h with
  | zero => exact ⟨0,.idle _,le_rfl⟩
  | succ d ih =>
    obtain ⟨xs,f⟩ := h
    cases xs with
    | nil =>
      obtain ⟨k,z,le⟩ := ih ⟨[],f⟩
      exact ⟨k,z,by omega⟩
    | cons a xs =>
      obtain ⟨k,z,le⟩ := ih ⟨xs,a::f⟩
      exact ⟨2+k,.chain (.read a xs f) z,by omega⟩

def fresh (xs : List Bool) : Head := ⟨xs,[]⟩

theorem sending (xs dst : List Bool) :
    Path (fresh dst) (send xs dst).2 (fresh (send xs dst).1) := by
  have e : vacate xs [] = [] := by
    apply List.length_eq_zero_iff.mp
    simp [Forest.Stream.OperandTape.vacate_length]
  rw [send_eq]
  have h := push xs dst []
  rw [e] at h
  exact h

theorem marking (a : Bus b) (dst : List Bool) :
    ∃ k, Path (fresh dst) k (fresh (address b a dst).1) ∧ k ≤ (address b a dst).2 := by
  have h := sending (putSlot b a []).1 dst
  rw [send_eq] at h
  simp only [address_eq]
  exact ⟨_,h,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.Path.grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.push
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.pop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.saving
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.restoring
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.reading
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.sending
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.marking
