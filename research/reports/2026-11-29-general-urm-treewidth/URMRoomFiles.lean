import URMRoomWrite
import URMStorageTerminal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Routing
open Memory.Frame (marks)
variable {A R n m j : ℕ} {b s : List Bool} {v : Files}

def Limits (n m A R : ℕ) (v : Files) :=
  Bounded A (2+(n+1)) v.bank ∧ Bounded R (cellBits n m) v.regs

def bound (n m A R : ℕ) := 2*(A+R)+5*((2+(n+1))+cellBits n m)

theorem Limits.space (h : Limits n m A R v) : v.space ≤ bound n m A R := by
  have x := h.1.space
  have y := h.2.space
  unfold Files.space bound
  omega

theorem read (ok : readyFiles v n m b s) (h : Limits n m A R v) (u : List Bool) (x : Wire) :
    Limits n m A R (readPin u v x).files :=
  ⟨(pick h.1 ok.1 x.edges []).1,(pick h.2 ok.2 x.regs []).1⟩

theorem bypass (ok : readyFiles v n m b s) (h : Limits n m A R v) (x y : List Bool) :
    Limits n m A R (bypassPin v x y).files :=
  ⟨(pick h.1 ok.1 y []).1,h.2⟩

/-- Five selections on two packs. The caps do not increase
even when both flags request a bypass. -/
theorem issue_limits (ok : readyFiles v n m b s) (h : Limits n m A R v) (w : Block n m j) :
    Limits n m A R (issue (marks (2+(n+1))) v (encode w)).1.files := by
  have one := (readPin_spec ok w.left).2.1
  have two := (readPin_spec one w.right).2.1
  have l := read ok h (marks (2+(n+1))) (wire w.left)
  have r := read one l (marks (2+(n+1))) (wire w.right)
  have eta (x : Wire) : Wire.mk x.base x.edges x.regs = x := rfl
  simp only [issue,encode,portCopy_eq,duplicate_eq,eta]
  exact bypass two r _ _

theorem write (ok : readyFiles v n m b s) (h : Limits n m A R v) (xs : List Bool)
    (len : xs.length = cellBits n m) :
    Limits n m A (R+cellBits n m) (Storage.commit v xs) :=
  ⟨h.1,grow h.2 ok.2 xs len⟩

theorem close (ok : readyFiles v n m b s) (h : Limits n m A R v) (xs : List Bool)
    (len : xs.length = cellBits n m) :
    let z := closeFiles v xs
    Limits n m A R z.files ∧ cells z.out = cellBits n m := by
  obtain ⟨field,stack,out⟩ := release h.2 ok.2 xs len
  exact ⟨⟨h.1,field,stack⟩,out⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Limits.space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.read
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.bypass
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.issue_limits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.write
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.close
