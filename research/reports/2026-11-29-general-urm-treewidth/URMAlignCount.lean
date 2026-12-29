import URMAlignRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open Sequential.Serial.Memory.Frame (marks)

/-- Collect the reversed activity mask during a single pass over
a fork of the payload. Short reads produce zeros, as in pull. -/
def activity : ℕ → List Bool → List Bool → ℕ → List Bool × List Bool × ℕ
  | 0, s, t, p => (t,s,p+1)
  | i+1, s, t, p => activity i s.tail (s.headD false::t) (p+6)

theorem activity_eq (b : ℕ) (xs t : List Bool) (p : ℕ) :
    activity b xs t p =
      ((List.ofFn (Sequential.pull b xs).value).reverse ++ t,(Sequential.pull b xs).rest,p+6*b+1) := by
  induction b generalizing xs t p with
  | zero => rfl
  | succ b ih =>
    simp only [activity,Sequential.pull,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,ih,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1 <;> congr 1 <;> omega

/-- A countdown of d+1 steps. On the last bit of a stride issue
a mark and restart. Counts and the reload are grouped operations.
Reserve the mark write even on a nonterminal bit. -/
def strides (d : ℕ) : List Bool → ℕ → ℕ × ℕ × ℕ
  | [], k => (0,k,1)
  | _::xs, 0 =>
    let t := strides d xs d
    (t.1+1,t.2.1,t.2.2+6)
  | _::xs, k+1 =>
    let t := strides d xs k
    (t.1,t.2.1,t.2.2+6)

theorem balance (d : ℕ) (xs : List Bool) (k : ℕ) (hk : k ≤ d) :
    let r := strides d xs k
    r.1*(d+1)+k = xs.length+r.2.1 ∧ r.2.1 ≤ d ∧ r.2.2 = 6*xs.length+1 := by
  induction xs generalizing k with
  | nil => simp [strides,hk]
  | cons x xs ih =>
    cases k with
    | zero =>
      obtain ⟨a,b,c⟩ := ih d le_rfl
      simp only [strides,Nat.succ_mul,List.length_cons]
      exact ⟨by omega,b,by omega⟩
    | succ k =>
      obtain ⟨a,b,c⟩ := ih k (by omega)
      simp only [strides,List.length_cons]
      exact ⟨by omega,b,by omega⟩

theorem strides_eq (d m : ℕ) (xs : List Bool) (len : xs.length = m*(1+d)) :
    strides d xs d = (m,d,6*(m*(1+d))+1) := by
  have h := balance d xs d le_rfl
  generalize he : strides d xs d = result at h ⊢
  obtain ⟨a,b,c⟩ := result
  simp only [len,Nat.add_comm 1 d] at h ⊢
  have eq : a = m := by
    rcases lt_trichotomy a m with lt|eq|gt
    · have f := Nat.mul_le_mul_right (d+1) (show a+1 ≤ m by omega)
      rw [Nat.succ_mul] at f
      omega
    · exact eq
    · have f := Nat.mul_le_mul_right (d+1) (show m+1 ≤ a by omega)
      rw [Nat.succ_mul] at f
      omega
  subst a
  congr 1 <;> congr 1 <;> omega

theorem skip_length (k : ℕ) (xs : List Bool) (p : ℕ) (h : k ≤ xs.length) :
    (skipBits k xs p).1.length = xs.length-k ∧ (skipBits k xs p).2 = p+4*k+1 := by
  induction k generalizing xs p with
  | zero => simp [skipBits]
  | succ k ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [List.length_cons] at h
      obtain ⟨a,b⟩ := ih xs (p+4) (by omega)
      rw [skipBits,List.length_cons]
      exact ⟨by omega,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.activity_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.balance
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.strides_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.skip_length
