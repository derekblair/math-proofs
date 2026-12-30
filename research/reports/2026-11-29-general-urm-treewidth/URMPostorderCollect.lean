import URMPostorderIssue

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b d w : ℕ}

/-- One slot of the insertion network. On a match the key remains
live even when the two signed masses cancel. On a miss the pending
entry continues only if the old slot was occupied. -/
def cell (x y : Slot b d w) : Block (Slot b d w × Slot b d w) :=
  let p := data x
  let q := data y
  let test := same p.1 q.1
  let v := compete p.2 q.2
  let head := if x.isSome then
      if y.isSome then (if test.bits then some (q.1,v.bits) else y) else x
    else y
  let carry := if y.isSome && !test.bits then x else none
  ⟨(head,carry),test.gates + v.gates + 16*rowBits b d w + 2⟩

def cellFee (b d w : ℕ) :=
  16*stateBits b+1 + bestFee d w (coeffBits b d) + 16*rowBits b d w + 2

theorem cell_gates (x y : Slot b d w) : (cell x y).gates = cellFee b d w := by
  simp only [cell,compete_gates,same,cellFee]

def insertRow (x : Slot b d w) : Tape b d w → Block (Tape b d w)
  | [] => ⟨[],0⟩
  | y::ys =>
    let a := cell x y
    let r := insertRow a.bits.2 ys
    ⟨a.bits.1 :: r.bits,a.gates + r.gates⟩

theorem insert_size (x : Slot b d w) (ys : Tape b d w) :
    (insertRow x ys).bits.length = ys.length ∧
    (insertRow x ys).gates = ys.length * cellFee b d w := by
  induction ys generalizing x with
  | nil => simp [insertRow]
  | cons y ys ih =>
    simp only [insertRow,cell_gates,List.length_cons,(ih _).1,(ih _).2,Nat.succ_mul,true_and]
    exact add_comm _ _

theorem insert_none (ys : Tape b d w) : (insertRow none ys).bits = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have h : (cell none y).bits = (y,none) := by simp [cell]
    rw [insertRow]
    simp only [h,ih]

variable (e : Book b)

theorem insert_eq (x : Entry b) (hx : Valid d w x) (n : ℕ) (ys : File b)
    (ok : Fits d w n ys) (room : (put x.1 x.2 ys).length ≤ n) :
    (insertRow (some (encode e d w x)) (fill n (batch e d w ys))).bits =
      fill n (batch e d w (put x.1 x.2 ys)) := by
  induction n generalizing ys with
  | zero =>
    have len := ok.1
    rw [List.eq_nil_of_length_eq_zero (by omega : ys.length = 0)] at room
    simp [put] at room
  | succ n ih =>
    cases ys with
    | nil =>
      simp only [put,batch,List.map_nil,List.map_cons,fill_empty,fill_cons,insertRow]
      simp [cell,insert_none]
    | cons y ys =>
      have hy := ok.2 y List.mem_cons_self
      have tail : Fits d w n ys :=
        ⟨Nat.le_of_succ_le_succ ok.1,fun _ h => ok.2 _ (List.mem_cons_of_mem _ h)⟩
      have step : put x.1 x.2 (y :: ys) =
          if x.1 = y.1 then (y.1,best x.2 y.2)::ys else y :: put x.1 x.2 ys := by
        cases y; rfl
      rw [step] at room ⊢
      by_cases h : x.1 = y.1
      · have test := (same_addr e hx.1 hy.1).mpr h
        simp only [ite_eq_left h,batch,List.map_cons,fill_cons,insertRow]
        simp [cell,encode,data,test,compete_load d (coeffBits b d) x.2 y.2 hx.2.1 hy.2.1,insert_none]
      · have test := Bool.eq_false_iff.mpr (mt (same_addr e hx.1 hy.1).mp h)
        rw [ite_eq_right h,List.length_cons] at room
        have recStep := ih ys tail (Nat.le_of_succ_le_succ room)
        simp only [ite_eq_right h,batch,List.map_cons,fill_cons,insertRow]
        simp only [cell,encode,data,Option.getD_some,Option.isSome_some,test,
          Bool.not_false,Bool.and_self,Bool.false_eq_true,ite_false,ite_true]
        exact congrArg (List.cons (some (encode e d w y))) recStep

/-- Every physical raw position traverses all S table positions. -/
def gather : Tape b d w → Block (Tape b d w)
  | [] => ⟨fill (states b) [],0⟩
  | x::xs =>
    let r := gather xs
    let s := insertRow x r.bits
    ⟨s.bits, r.gates+s.gates⟩

theorem gather_size (xs : Tape b d w) :
    (gather xs).bits.length = states b ∧
    (gather xs).gates = xs.length * (states b * cellFee b d w) := by
  induction xs with
  | nil => simp [gather,fill]
  | cons x xs ih =>
    simp only [gather,(insert_size _ _).1,(insert_size _ _).2,ih.1,ih.2,
      List.length_cons,Nat.succ_mul,true_and]

theorem gather_eq (raw : Tape b d w) (xs : File b)
    (ok : Local d w xs) (h : live raw = batch e d w xs) :
    (gather raw).bits = frame e d w (collect xs) := by
  induction raw generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons => simp [live,batch] at h
  | cons p raw ih =>
    rw [gather]
    cases p with
    | none =>
      change (insertRow none (gather raw).bits).bits = _
      rw [insert_none]
      exact ih xs ok h
    | some v =>
      cases xs with
      | nil => simp [live,batch] at h
      | cons x xs =>
        have eq : v = encode e d w x ∧ live raw = batch e d w xs := List.cons.inj h
        simp only [eq.1,ih xs (local_tail ok) eq.2]
        exact insert_eq e x (ok.1.2 _ List.mem_cons_self) (states b) (collect xs)
          (ok.2 1) (ok.2 0).1

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cell_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.insert_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.insert_none
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.insert_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.gather_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.gather_eq
