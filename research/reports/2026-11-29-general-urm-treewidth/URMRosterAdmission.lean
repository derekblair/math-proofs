import URMRosterDensity
import URMFeedRestore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits Routing
open Stream.Returns (Head putBit getBit)

def restrictionPass {b n m q d : ℕ} (a : Fin b → Bool) (p : Canon.Pins b n m)
    (u : Fin m → Fin q) (z : Fin (b+q) → Bus d) :=
  side ((positions b m).map (slot a p (sideWords u z)))

/-- Use one register for the whole pair. Each visit gets its own
copy through one push and one pop, also on rejected pairs. -/
def deliver (a : Bool) : Bool × ℕ :=
  match getBit (putBit a ⟨[],[]⟩) with
  | none => (false,3)
  | some (b,_) => (b,5)

theorem deliver_eq (a : Bool) : deliver a = (a,5) := rfl

variable (b n k m j : ℕ)

def single (p : Canon.Pins b n m) (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1))) :=
  let a := fun i => p.1 i 0
  let r := dense (proposal a z)
  let l := restrictionPass a p ((insertion m).symm ∘ some) z
  (r.1 && l.1,r.2+l.2+1)

def joint (p : Canon.Pins b n m) (u : Canon.Pins b k j) (cached : Bool)
    (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) :=
  let a := fun i => p.1 i 0
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  let ok := deliver cached
  let r := dense (proposal a z)
  let l := restrictionPass a p (f.symm ∘ Sum.inl) z
  let t := restrictionPass a u (f.symm ∘ Sum.inr) z
  (ok.1 && (r.1 && (l.1 && t.1)),ok.2+r.2+l.2+t.2+3)

def singleFee :=
  let d := slotDepth b b (m+1)
  densityFee (b+(m+1)) d + sideFee (b+m) (fieldWidth b n m) d + 1

def jointFee :=
  let d := slotDepth b b (m+j)
  5 + densityFee (b+(m+j)) d + sideFee (b+m) (fieldWidth b n m) d +
    sideFee (b+j) (fieldWidth b k j) d + 3

theorem single_eq (x : Bus (rowWidth b n m)) (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1))) :
    single b n m ((Canon.layout b n m).parse x) z =
      ((insertGate b n m x z).value,singleFee b n m) := by
  simp only [single,restrictionPass,density_eq,side_eq,insertGate,singleFee]

theorem joint_eq (x : Bus (rowWidth b n m)) (y : Bus (rowWidth b k j))
    (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) :
    let p := (Canon.layout b n m).parse x
    let u := (Canon.layout b k j).parse y
    joint b n k m j p u (Emit.report (Emit.run (Emit.entry p u))).ok z =
      ((joinGate b n k m j x y z).value,jointFee b n k m j) := by
  simp only [joint,restrictionPass,deliver_eq,Emit.spec,density_eq,side_eq,joinGate,jointFee]

theorem single_le : singleFee b n m ≤ 32*insertPrice b n m := by
  have r := density_le (b+(m+1)) (slotDepth b b (m+1))
  have l := side_le (b+m) (fieldWidth b n m) (slotDepth b b (m+1))
  simp only [singleFee,insertPrice]
  omega

theorem joint_le : jointFee b n k m j ≤ 32*CodeGen.joinPrice b n k m j := by
  have r := density_le (b+(m+j)) (slotDepth b b (m+j))
  have l := side_le (b+m) (fieldWidth b n m) (slotDepth b b (m+j))
  have t := side_le (b+j) (fieldWidth b k j) (slotDepth b b (m+j))
  simp only [jointFee,CodeGen.joinPrice]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.deliver_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.single_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.joint_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.single_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.joint_le
