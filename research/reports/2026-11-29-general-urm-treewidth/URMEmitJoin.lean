import URMEmitReplay
import URMCodeBitCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

open KeyBits Routing

/-- The density and two side tests still use the earlier circuit
model. Cache the compatibility result across the proposed rank codes.
Keep the full five gates per slot in each admission bill. -/
def test {b n k m j : ℕ} (p : Canon.Pins b n m) (q : Canon.Pins b k j)
    (ok : Output Bool) (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) : Output Bool :=
  let a := fun i => p.1 i 0
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  let r := paddedDensity a z
  let l := paddedSide a p (f.symm ∘ Sum.inl) z
  let t := paddedSide a q (f.symm ∘ Sum.inr) z
  ⟨ok.value && (r.value && (l.value && t.value)),ok.gates+r.gates+l.gates+t.gates+3⟩

variable (b n k m j : ℕ)

theorem test_eq (x : Bus (rowWidth b n m)) (y : Bus (rowWidth b k j)) :
    let p := (Canon.layout b n m).parse x
    let q := (Canon.layout b k j).parse y
    test p q (compatible p q) = joinGate b n k m j x y := by
  intro p q
  rw [compatible_eq] <;> rfl

def screen (z : Bus (jointWidth b n k m j)) : Tally (List Bool) × Report :=
  let x := front (rowWidth b n m) (rowWidth b k j) z
  let y := back (rowWidth b n m) (rowWidth b k j) z
  let p := (Canon.layout b n m).parse x
  let q := (Canon.layout b k j).parse y
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  let r := report (run (entry p q))
  (runMask (rowMask b n m x) f (test p q ⟨r.ok,r.gates⟩) (fits_word b b (m+j)),r)

theorem screen_eq (z : Bus (jointWidth b n k m j)) :
    (screen b n k m j z).1 = joinBits b n k m j z := by
  let x := front (rowWidth b n m) (rowWidth b k j) z
  let y := back (rowWidth b n m) (rowWidth b k j) z
  let p := (Canon.layout b n m).parse x
  let q := (Canon.layout b k j).parse y
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  change runMask (rowMask b n m x) f (test p q (compatible p q)) (fits_word b b (m+j)) = _
  rw [test_eq b n k m j x y] <;> rfl

theorem screen_price (z : Bus (jointWidth b n k m j)) :
    let u := screen b n k m j z
    u.2.work = 80*b+2 ∧ u.2.work ≤ 16*u.1.gates := by
  intro u
  have paid : u.2.work = 80*b+2 := by simp only [u,screen,spec]
  refine ⟨paid,?_⟩
  let x := front (rowWidth b n m) (rowWidth b k j) z
  let count := Fintype.card (Code (Pins (rowMask b n m x) (Fin m ⊕ Fin j)))
  have pos : 1 ≤ count := by
    unfold count
    rw [← Finset.card_univ]
    exact Finset.card_pos.mpr ⟨fun _ => 0,Finset.mem_univ _⟩
  have le : joinPrice b n k m j ≤ count * joinPrice b n k m j :=
    by simpa only [one_mul] using Nat.mul_le_mul_right (joinPrice b n k m j) pos
  rw [paid]
  unfold u
  rw [screen_eq,(joinBits_cost b n k m j z).1]
  simp only [count,x,joinPrice] at le ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.test_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.screen_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.screen_price
