import MathProofs.DyadicRank.StackChecks

/-! Generate stack instructions by prepending to a continuation.
Charge a branch per plan constructor and the tag and size bits both
on emission and on fetch. The interpreter tests actual carries. -/
namespace DyadicRank.BufferStack

def visits : Plan → ℕ
  | .empty => 1
  | .seq p q => visits p + visits q + 1
  | .frame _ p => visits p + 1

def payload : Move → ℕ
  | .push n => n
  | .pop n => n

theorem payload_le (p : Plan) : ∀ m ∈ code p, payload m ≤ peak p := by
  induction p with
  | empty => simp [code]
  | seq p q ih jh =>
    intro m h
    rw [code,List.mem_append] at h
    exact h.elim (fun t => (ih m t).trans (le_max_left _ (peak q)))
      (fun t => (jh m t).trans (le_max_right (peak p) _))
  | frame n p ih =>
    intro m h
    rw [code,List.mem_cons,List.mem_append,List.mem_singleton] at h
    rcases h with rfl | h | rfl
    · exact Nat.le_add_right _ _
    · exact (ih m h).trans (Nat.le_add_left _ _)
    · exact Nat.le_add_right _ _

def emitPlan (L : ℕ) : Plan → List Move → List Move × ℕ
  | .empty, l => (l,1)
  | .seq p q, l =>
    let v := emitPlan L q l
    let u := emitPlan L p v.1
    (u.1,u.2+v.2+1)
  | .frame n p, l =>
    let u := emitPlan L p (.pop n :: l)
    (.push n :: u.1,u.2+1+2*(2*(L+1)))

theorem emitPlan_spec (L : ℕ) (p : Plan) (l : List Move) :
    emitPlan L p l = (code p ++ l,visits p + steps p*(2*(L+1))) := by
  induction p generalizing l with
  | empty => simp [emitPlan,steps,visits,code]
  | seq p q ih jh =>
    simp only [emitPlan,jh,ih,code,List.append_assoc,visits,steps_seq,add_mul]
    exact Prod.ext rfl (by dsimp only; omega)
  | frame n p ih =>
    simp only [emitPlan,ih,code,List.cons_append,List.append_assoc,List.nil_append,
      visits,steps_frame,add_mul]
    exact Prod.ext rfl (by dsimp only; omega)

def interpret (L cap : ℕ) : List Move → ℕ → ℕ → Option (ℕ × ℕ)
  | [], x, c => some (x,c+1)
  | .push n :: l, x, c =>
    match reserve L cap x n with
    | none => none
    | some u => interpret L cap l u.1 (c+u.2)
  | .pop n :: l, x, c =>
    match release L x n with
    | none => none
    | some u => interpret L cap l u.1 (c+u.2)

variable {L cap : ℕ}

theorem interpret_code (hc : cap < 2^L) (p : Plan) (l : List Move) (x c : ℕ)
    (hx : x+peak p ≤ cap) :
    interpret L cap (code p ++ l) x c = interpret L cap l x (c+bill L p) := by
  induction p generalizing l x c with
  | empty => simp [code,bill]
  | seq p q ih jh =>
    rw [peak] at hx
    rw [code,List.append_assoc,ih _ x c (by omega),jh _ x _ (by omega),bill,add_assoc]
  | frame n p ih =>
    rw [peak] at hx
    have hu : reserve L cap x n = some (x+n,2*L+3) := by
      rw [reserve_spec (x := x) (n := n) hc (by omega) (by omega),ite_eq_left (show x+n ≤ cap by omega)]
    have hw : release L (x+n) n = some (x,L+2) := by
      rw [release_spec (L := L) (x := x+n) (n := n) (by omega) (by omega),
        ite_eq_left (show n ≤ x+n by omega),Nat.add_sub_cancel]
    rw [code,List.cons_append,List.append_assoc,interpret,hu]
    simp only [List.cons_append,List.nil_append]
    rw [ih _ (x+n) _ (by omega),interpret,hw]
    simp only [bill,add_assoc]

def control (L cap : ℕ) (p : Plan) :=
  let u := emitPlan L p []
  interpret L cap u.1 0 u.2

def controlCost (L : ℕ) (p : Plan) :=
  visits p + steps p*(2*(L+1)) + bill L p + 1

theorem control_spec (hc : cap < 2^L) (p : Plan) (hp : peak p ≤ cap) :
    control L cap p = some (0,controlCost L p) := by
  unfold control
  rw [emitPlan_spec]
  exact interpret_code hc p [] 0 (visits p + steps p*(2*(L+1))) ((Nat.zero_add _).trans_le hp)

theorem control_le (L : ℕ) (p : Plan) (hp : visits p ≤ 3*steps p+1) :
    controlCost L p ≤ steps p*(4*L+8)+2 := by
  have h := bill_le L p
  unfold controlCost
  linarith only [hp,h]

end DyadicRank.BufferStack
