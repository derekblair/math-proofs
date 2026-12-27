import URMLinkWrite

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open KeyBits Assembly Selector

/-- Only a product can depend on another local computation. -/
inductive Task (w h n m : ℕ) where
  | use (x : Operand w h n m)
  | skip (e : Bus w) (data : Wires n m)
  | times (x : Operand w h n m) (tail : Task w h n m)

variable {V : Type} {h w n m : ℕ}

def perform (s : Buffer w h n m) : Task w h n m → Buffer w h n m × Operand w h n m
  | .use x => (s,x)
  | .skip e data =>
    let a := edgeArg h e data
    appendOp s true false a a
  | .times x tail =>
    let r := perform s tail
    appendOp r.1 false false x r.2

def taskOf (h n : ℕ) (p : BitField (Sym2 V) w) : Job V m → Task w h n m
  | .use x => .use (absolute h n p x)
  | .skip e c => .skip (p.bits e) (loadValue n (0,c))
  | .times x tail => .times (absolute h n p x) (taskOf h n p tail)

theorem send_length (s : Book V n m) (j : Job V m) :
    s.length ≤ (send s j).1.length := by
  induction j with
  | use => exact le_rfl
  | skip => exact Nat.le_succ _
  | times x y ih => exact ih.trans (Nat.le_succ _)

theorem perform_spec (p : BitField (Sym2 V) w) (s : Book V n m) (j : Job V m)
    (fit : (send s j).1.length < 2^h) :
    perform (snapshot h p s) (taskOf h n p j) =
      (snapshot h p (send s j).1,absolute h n p (send s j).2) := by
  induction j with
  | use => rfl
  | skip e c => exact append_skip p s (h := h) fit e c
  | times x y ih =>
    change (send s y).1.length+1 < 2^h at fit
    have small : (send s y).1.length < 2^h := by omega
    rw [taskOf,perform,ih small]
    exact append_mul p (send s y).1 fit x (send s y).2

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.send_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.perform_spec
