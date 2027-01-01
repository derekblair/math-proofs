import URMEmitInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

open KeyBits Routing
variable (b n k m j : ℕ)

/-- The other admission components still receive parsed child wires.
The compatibility component only uses the two child payload tapes
and one unary bag width. -/
def stagedRows (z : Bus (jointWidth b n k m j)) : Tally (List Bool) × Checked :=
  let x := front (rowWidth b n m) (rowWidth b k j) z
  let y := back (rowWidth b n m) (rowWidth b k j) z
  let p := (Canon.layout b n m).parse x
  let q := (Canon.layout b k j).parse y
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  let r := checkRows (timer b) (payload x) (payload y)
  (runMask (rowMask b n m x) f (test p q ⟨r.reply.ok,r.reply.gates⟩) (fits_word b b (m+j)),r)

theorem admission_eq (z : Bus (jointWidth b n k m j)) :
    (stagedRows b n k m j z).1 = joinBits b n k m j z := by
  let x := front (rowWidth b n m) (rowWidth b k j) z
  let y := back (rowWidth b n m) (rowWidth b k j) z
  have h := (checkRows_spec b n k m j x y).1
  unfold x y at h
  rw [← screen_eq]
  simp only [stagedRows,screen,h]

theorem admission_bound (z : Bus (jointWidth b n k m j)) :
    let u := stagedRows b n k m j z
    u.2.work ≤ 168*b+12 ∧ u.2.work ≤ 34*u.1.gates := by
  intro u
  let x := front (rowWidth b n m) (rowWidth b k j) z
  let y := back (rowWidth b n m) (rowWidth b k j) z
  have le : u.2.work ≤ 168*b+12 := (checkRows_spec b n k m j x y).2.2.2
  have same : u.1 = (screen b n k m j z).1 :=
    (admission_eq b n k m j z).trans (screen_eq b n k m j z).symm
  obtain ⟨fee,price⟩ := screen_price b n k m j z
  refine ⟨le,?_⟩
  rw [same]
  have floor : 5*b+1 ≤ (screen b n k m j z).1.gates := by omega
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.admission_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.admission_bound
