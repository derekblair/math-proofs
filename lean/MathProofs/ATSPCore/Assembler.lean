import MathProofs.ATSPCore.Relocation

/-! Append one expression per output and fix the older output addresses.
A list specifying the output order is the only enumeration required. -/
namespace ATSPCore.Emit
open Circuit
variable {I O : Type} {b k n m : ℕ}

variable [DecidableEq O]

structure Bundle (I O : Type) where
  ops : List (Instruction I)
  read : O → Pin I

def extend (a : Form.Block I) (i : O) (r : Bundle I O) : Bundle I O :=
  ⟨a.ops++r.ops,fun j => if j = i then a.out else shiftPin a.ops.length (r.read j)⟩

def join (f : O → Form I) : List O → Bundle I O
  | [] => ⟨[],fun _ => .low⟩
  | i::l => extend (f i).emit i (join f l)

theorem linked (f : O → Form I) (l : List O) :
    let r := join f l
    ordered r.ops ∧ (∀ j, (r.read j).valid r.ops.length) ∧
      ∀ j ∈ l, ∀ x, (r.read j).get x (execute x r.ops) = (f j).val x := by
  induction l with
  | nil => exact ⟨trivial,fun _ => trivial,by simp⟩
  | cons i l ih =>
    obtain ⟨ol,vl,el⟩ := ih
    obtain ⟨a,b,c⟩ := (f i).compiled _ ol
    simp only [join,extend]
    refine ⟨a,fun j => ?_,fun j hj x => ?_⟩
    · split
      · exact b
      rw [List.length_append]
      exact relocated (vl j)
    split
    next e => subst j; exact c x
    next e =>
      rw [keep]
      exact el j ((List.mem_cons.mp hj).resolve_left e) x

def assemble (f : O → Form I) (l : List O) : Net I O :=
  ⟨(join f l).ops,(join f l).read,(linked f l).1,(linked f l).2.1⟩

theorem run (f : O → Form I) (l : List O) (full : ∀ i, i ∈ l) (x : I → Bool) (i : O) :
    (assemble f l).run x i = (f i).val x := (linked f l).2.2 i (full i) x

theorem count {f : O → Form I} (l : List O) (g : ∀ i, (f i).size ≤ k) :
    (assemble f l).ops.length ≤ l.length*k := by
  change (join f l).ops.length ≤ _
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    simp only [join,extend,List.length_append,Form.length,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (f i).size]
    exact Nat.add_le_add ih (g i)

end ATSPCore.Emit
