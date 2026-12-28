import URMRosterAdmission

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits Routing
open Stream.Returns (Head putBit getBit)

def bill (p : ℕ) (x : Bool × ℕ) : Output Bool := ⟨x.1,p+x.2⟩

def extraWork (n : ℕ) (z : Tally (List Bool)) : Tally (List Bool) :=
  {z with gates := z.gates+n}

/-- Run the same counter and filter. The serial result supplies
the actual decision, with its work added to the old gate field.
No cost depends on the number of successes. -/
theorem pump {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Code (Pins a E)))
    (ref : (Fin (b+q) → Bus d) → Output Bool)
    (ok : ∀ c, (ref (fields a f d c)).value = true ↔ c ∈ A)
    (size : Fintype.card (Pins a E) < 2^d)
    (test : (Fin (b+q) → Bus d) → Bool × ℕ) (p w : ℕ)
    (old : ∀ z, (ref z).gates = p) (same : ∀ z, test z = ((ref z).value,w)) :
    filterBits a f (fun z => bill p (test z)) size =
      extraWork (Fintype.card (Code (Pins a E))*w) (filterBits a f ref size) := by
  let g := fun z => bill p (test z)
  have spec (c : Code (Pins a E)) : (g (fields a f d c)).value = true ↔ c ∈ A := by
    simp only [g,bill,same,ok]
  have was := test_sum (fun c => ref (fields a f d c)) (referenceCodes a f) p
    (fun c => old (fields a f d c))
  have now := test_sum (fun c => g (fields a f d c)) (referenceCodes a f) (p+w)
    (fun c => by simp only [g,bill,same])
  have len : (referenceCodes a f).length = Fintype.card (Code (Pins a E)) := product_length a f
  change filterBits a f g size = _
  rw [filterBits_eq a f A g spec size,filterBits_eq a f A ref ok size]
  simp only [extraWork,now,was,len,Nat.mul_add,Nat.add_assoc]

variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j)

def unaryWork := Fintype.card (Code (Introduce.Domain s))*singleFee b n m

def binaryWork := joinVisits s t * jointFee b n k m j

def insertOn (x : Bus (rowWidth b n m)) :=
  let h := rowWidth b n m
  let p := (Canon.layout b n m).parse (loadChild x []).word
  addTraffic (h+h) (filterBits s.1 (insertion m)
    (fun z => bill (insertPrice b n m) (single b n m p z)) (insert_room s))

def insertRun := insertOn s ((rowField b n m).bits s)

theorem insertRun_eq : insertRun s = extraWork (unaryWork s) (insertInput s) := by
  have h := pump s.1 (insertion m) (Introduce.cells s) (insertTest s)
    (insertTest_iff s) (insert_room s)
    (single b n m ((Canon.layout b n m).parse ((rowField b n m).bits s)))
    (insertPrice b n m) (singleFee b n m) (insertTest_gates s)
    (single_eq b n m ((rowField b n m).bits s))
  rw [insertInput_eq s (insert_room s)]
  simp only [insertRun,insertOn,loadChild_eq,h,extraWork,unaryWork,addTraffic,insertTest]
  <;> rfl

theorem unary_le : unaryWork s ≤ 32*insertCharge s := by
  unfold unaryWork insertCharge
  have h := Nat.mul_le_mul_left (Fintype.card (Code (Introduce.Domain s))) (single_le b n m)
  rw [mul_left_comm _ 32] at h
  omega

theorem binary_le : binaryWork s t ≤ 32*joinCharge s t := by
  unfold binaryWork joinCharge
  have h := Nat.mul_le_mul_left (joinVisits s t) (joint_le b n k m j)
  rw [mul_left_comm _ 32] at h
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.pump
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.insertRun_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.unary_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.binary_le
