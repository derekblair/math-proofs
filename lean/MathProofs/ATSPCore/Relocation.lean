import MathProofs.ATSPCore.Boolean

/-! Emit ordered two-input instructions without searching a bank of
truth functions. Older registers are addressed relative to the new block. -/
namespace ATSPCore.Emit
open Circuit
variable {I O : Type} {b k n m : ℕ}

def shiftPin (k : ℕ) : Pin I → Pin I
  | .localBit i => .localBit (k+i)
  | .input i => .input i
  | .low => .low

lemma relocated {p : Pin I} (a : p.valid n) : (shiftPin k p).valid (k+n) := by
  cases p with
  | localBit i => exact Nat.add_lt_add_left a _
  | _ => trivial

lemma older (p : Pin I) (x : I → Bool) (r s : List Bool) :
    (shiftPin r.length p).get x (r++s) = p.get x s := by
  cases p with
  | localBit i => simp [shiftPin,Pin.get,List.getElem?_append_right]
  | _ => rfl

lemma suffix (x : I → Bool) (u v : List (Instruction I)) :
    ∃ r, r.length = u.length ∧ execute x (u++v) = r++execute x v := by
  induction u with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons i u ih =>
    obtain ⟨r,e,t⟩ := ih
    refine ⟨i.table (i.a.get x (execute x (u++v))) (i.b.get x (execute x (u++v)))::r,
      by simp [e],?_⟩
    change _ :: execute x (u++v) = _ :: (r ++ execute x v)
    exact congrArg (List.cons (i.table (i.a.get x (execute x (u++v)))
      (i.b.get x (execute x (u++v))))) t

lemma keep (p : Pin I) (x : I → Bool) (u v : List (Instruction I)) :
    (shiftPin u.length p).get x (execute x (u++v)) = p.get x (execute x v) := by
  obtain ⟨r,e,t⟩ := suffix x u v
  rw [t,← e,older]

inductive Form (I : Type)
  | low
  | port (x : I)
  | gate (f : Bool → Bool → Bool) (a b : Form I)

namespace Form

def val (x : I → Bool) : Form I → Bool
  | low => false
  | port i => x i
  | gate f a b => f (a.val x) (b.val x)

def size : Form I → ℕ
  | low | port _ => 0
  | gate _ a b => a.size + b.size + 1

structure Block (I : Type) where
  ops : List (Instruction I)
  out : Pin I

def fuse (f : Bool → Bool → Bool) (a b : Block I) : Block I :=
  ⟨⟨shiftPin b.ops.length a.out,b.out,f⟩ :: (b.ops++a.ops), .localBit 0⟩

def emit : Form I → Block I
  | low => ⟨[],.low⟩
  | port i => ⟨[],.input i⟩
  | gate f a b => fuse f a.emit b.emit

lemma length (a : Form I) : a.emit.ops.length = a.size := by
  induction a <;> simp_all [emit,size,fuse,Nat.add_comm]

theorem compiled (a : Form I) (l : List (Instruction I)) (h : ordered l) :
    let r := a.emit
    ordered (r.ops++l) ∧ r.out.valid (r.ops++l).length ∧
      ∀ x, r.out.get x (execute x (r.ops++l)) = a.val x := by
  induction a generalizing l with
  | low | port => exact ⟨h,trivial,fun _ => rfl⟩
  | gate f a b ia ib =>
    obtain ⟨oa,pa,ea⟩ := ia l h
    obtain ⟨ob,pb,eb⟩ := ib _ oa
    simp only [emit,fuse,List.cons_append,List.append_assoc]
    refine ⟨⟨ob,?_,pb⟩,Nat.zero_lt_succ _,fun x => ?_⟩
    · rw [List.length_append]
      exact relocated pa
    change f ((shiftPin b.emit.ops.length a.emit.out).get x
      (execute x (b.emit.ops ++ (a.emit.ops ++ l))))
      (b.emit.out.get x (execute x (b.emit.ops ++ (a.emit.ops ++ l)))) = _
    rw [keep,ea,eb]
    rfl

end Form

end ATSPCore.Emit
