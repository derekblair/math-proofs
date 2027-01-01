import URMCodeProduct

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {b q d : ℕ} {I E : Type}

/-- A zero at the high end of a little-endian bus. No data-dependent
selection or arithmetic is needed to compare with the wider counter. -/
def highZero : (n : ℕ) → Bus n → Bus (n+1)
  | 0, _ => fun _ => false
  | n+1, x => Fin.cases (x 0) (highZero n (fun i => x i.succ))

theorem highZero_digits {v : ℕ} (fit : v < 2^d) :
    highZero d (digits d v) = digits (d+1) v := by
  induction d generalizing v with
  | zero =>
    have h : v = 0 := by rw [pow_zero] at fit; omega
    subst v
    funext i
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  | succ d ih =>
    rw [pow_succ] at fit
    have tail := ih (v := v / 2) (by omega)
    rw [highZero]
    simp only [digits,Fin.cases_zero,Fin.cases_succ] at tail ⊢
    rw [tail]

/-- Reference digits in pin order. -/
def pinDigits [Fintype I] (d : ℕ) (c : Code I) : I → Bus d := fun i => digits d (c i).val

variable (a : Fin b → Bool) (f : Fin q ≃ E)

/-- Each active terminal or occurrence reads its own padded word.
The new pin or the two child blocks are positioned by f. -/
def pinBus (z : Fin (b+q) → Bus d) (i : Pins a E) : Bus d :=
  z (finSumFinEquiv (address a f i))

variable [Fintype E]

/-- One word per padded position, with zeroes at inactive slots. -/
def fields (d : ℕ) (c : Code (Pins a E)) (i : Fin (b+q)) :=
  digits d (Program.array a f c (finSumFinEquiv.symm i))

theorem pinBus_fields (d : ℕ) (c : Code (Pins a E)) :
    pinBus a f (fields a f d c) = pinDigits d c := by
  funext i
  have atPin : Program.array a f c (address a f i) = (c i).val := by
    cases i with
    | inl x => simp [Program.array,address,x.property]
    | inr y => simp [Program.array,address]
  simp only [pinBus,fields,Equiv.symm_apply_apply,atPin,pinDigits]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.highZero_digits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pinBus_fields
