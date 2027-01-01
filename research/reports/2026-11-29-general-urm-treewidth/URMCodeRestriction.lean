import URMCodeDensity
import URMCanonRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open KeyBits
variable {b n k m j d : ℕ} {E : Type} [Fintype E]
    (a : Fin b → Bool) (s : Row b n m) (f : Fin m → E)

/-- Compare the new ranks and independently decode the child's masked
comparison. In particular a missing active label cannot pass a diagonal. -/
def pairBit (d : ℕ) (bus : Pins a E → Bus d) (x y : Pins a (Fin m)) : Output Bool :=
  let z : Pins a (Fin m) → Bus (d+1) := fun i => Fin.cases false (bus (expose a f i))
  let cmp := wins d (z y) (z x)
  let old := Canon.ordered (Canon.pins s) (token a x) (token a y)
  ⟨Bool.xor (Bool.xor cmp.value old.value) true,cmp.gates+old.gates+2⟩

theorem pairBit_iff (room : Fintype.card (Pins a E) < 2^d)
    (c : Code (Pins a E)) (x y : Pins a (Fin m)) :
    (pairBit a s f d (pinDigits d c) x y).value = true ↔
      decide (c (expose a f x) ≤ c (expose a f y)) =
        (Summary.Bits.decode s).le (token a x) (token a y) := by
  have xnor (u v : Bool) : Bool.xor (Bool.xor u v) true = true ↔ u = v := by
    cases u <;> cases v <;> decide
  have cmp (u v : Pins a E) :
      (wins d (Fin.cases false (digits d (c v).val))
        (Fin.cases false (digits d (c u).val))).value = decide (c u ≤ c v) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change (wins d (word d (toLex ((c v).val,false)))
      (word d (toLex ((c u).val,false)))).value = true ↔ _
    rw [word_le (d := d) (toLex ((c u).val,false)) (toLex ((c v).val,false))
      (code_fit room c u) (code_fit room c v),Prod.Lex.le_iff']
    exact ⟨fun h => h.1,fun h => ⟨h,fun _ => le_rfl⟩⟩
  simp only [pairBit,pinDigits,xnor,cmp,Canon.ordered_value]

def restriction (d : ℕ) (bus : Pins a E → Bus d) :=
  let xs := pinList a (Equiv.refl (Fin m))
  checkAll (fun x => checkAll (pairBit a s f d bus x) xs) xs

theorem restriction_iff (room : Fintype.card (Pins a E) < 2^d) (c : Code (Pins a E)) :
    (restriction a s f d (pinDigits d c)).value = true ↔ Respects a (Summary.Bits.decode s) f c := by
  simp only [restriction,checkAll_iff _ _ (pinList_mem a (Equiv.refl (Fin m))),
    pairBit_iff a s f room,Respects]

def restrictionCost (l w d : ℕ) :=
  l * (l * (6*(d+1)+(6*w+2)+2+1) + 1)

theorem restriction_gates (d : ℕ) (bus : Pins a E → Bus d) :
    (restriction a s f d bus).gates =
      restrictionCost (Fintype.card (Pins a (Fin m))) (fieldWidth b n m) d := by
  rw [← (pinList_spec a (Equiv.refl (Fin m))).2.2]
  unfold restriction restrictionCost
  apply checkAll_gates
  intro x
  apply checkAll_gates
  intro y
  simp only [pairBit,wins_gates,Canon.ordered_gates]

variable (t : Row b k j)

/-- The left activity mask is the reference. Each slot needs an XOR,
a coverage AND, an OR and a complement before the conjunction. -/
def compatibleBits (p : Canon.Pins b n m) (r : Canon.Pins b k j) (i : Fin b) : Output Bool :=
  ⟨Bool.xor (Bool.xor (p.1 i 0) (r.1 i 0) || (p.2.1 i 0 && r.2.1 i 0)) true,4⟩

def compatibleAt := compatibleBits (Canon.pins s) (Canon.pins t)

theorem compatible_iff :
    (checkAll (compatibleAt s t) (indices b)).value = true ↔
      Compatible s.1 (Summary.Bits.decode s) (Summary.Bits.decode t) := by
  have localTest (u v x y : Bool) :
      Bool.xor (Bool.xor u v || (x && y)) true = true ↔
        u = u ∧ v = u ∧ (x = true → y = false) := by
    cases u <;> cases v <;> cases x <;> cases y <;> decide
  rw [checkAll_iff _ _ (fun i => index_mem i)]
  exact forall_congr' (fun i => localTest (s.1 i) (t.1 i) (s.2.1 i) (t.2.1 i))

theorem compatible_gates :
    (checkAll (compatibleAt s t) (indices b)).gates = b*5 := by
  rw [checkAll_gates (compatibleAt s t) (indices b) 4 (fun _ => rfl),indices,List.length_ofFn]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pairBit_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.restriction_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.restriction_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.compatible_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.compatible_gates
