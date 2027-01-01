import URMDirectPop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open CodeGen hiding Bank
open CodeGen.Roster CodeGen.Emit.Feed.Feeder
open Returns (Head)
variable {b : ℕ}

abbrev Param (b : ℕ) := {a : Head // a.live.length = b}
abbrev Meter := Bank × ℕ

def billed (step : Bank → Bank) (fee : ℕ) (z : Meter) : Meter :=
  (leave (step (enter z.1)),z.2+fee)

variable (a : Param b)

def unaryFilter (k : Key b) :=
  let z := serve a.val (stamp k.val)
  ((Reload.insert b z.1).2,z.2)

def pairFilter (k l : Key b) :=
  let z := servePair a.val (stamp k.val) (stamp l.val)
  ((Reload.join b z.1).2,z.2)

theorem unaryFilter_eq (k : Key b) :
    unaryFilter a k =
      (extraWork (Align.oneWork (row k).2.2) (insertInput (row k).2.2),setup a.val (row k)) := by
  obtain ⟨g,h⟩ := ready k
  simp only [unaryFilter,h,stamp_eq,(serve_eq a.val a.property (row k) g).1,Reload.insert_eq,
    Align.insert_eq (row k) g,setup]

theorem pairFilter_eq (k l : Key b) :
    pairFilter a k l =
      (extraWork (Align.twoWork (row k).2.2 (row l).2.2) (joinInput (row k).2.2 (row l).2.2),
        pairSetup a.val (row k) (row l)) := by
  obtain ⟨g,h⟩ := ready k
  obtain ⟨j,r⟩ := ready l
  simp only [pairFilter,h,r,stamp_eq,(servePair_eq a.val a.property (row k) (row l) g j).1,
    Reload.join_eq,Align.join_eq (row k) (row l) g j,pairSetup]

def addFee (u : State b) := 2+(setup a.val u + Align.oneBill u.2.2)
def joinFee (u v : State b) := 4+(pairSetup a.val u v + Align.twoBill u.2.2 v.2.2)

variable (w n m : ℕ)

/-- Screen even if the slot test suppresses the entire group.
The writer has a separate work field in the bank. -/
def onAdd (i : Fin b) (k : Key b) : Meter → Meter :=
  let z := unaryFilter a k
  billed (pushAdd w n m i (row k) z.1 (by rw [show z = _ from unaryFilter_eq a k] <;> rfl))
    (2+(z.2+z.1.gates))

def onPair (k l : Key b) : Meter → Meter :=
  let z := pairFilter a k l
  billed (pushJoin w n m (row k) (row l) z.1 (by rw [show z = _ from pairFilter_eq a k l] <;> rfl))
    (4+(z.2+z.1.gates))

theorem onAdd_eq (i : Fin b) (k : Key b) :
    onAdd a w n m i k = billed (emitAdd w n m i (row k)) (addFee a (row k)) := by
  simp only [onAdd,pushAdd_eq,unaryFilter_eq,extraWork,Align.insert_gates,addFee,Align.oneBill]

theorem onPair_eq (k l : Key b) :
    onPair a w n m k l =
      billed (emitJoin w n m (row k) (row l)) (joinFee a (row k) (row l)) := by
  simp only [onPair,pushJoin_eq,pairFilter_eq,extraWork,Align.join_gates,joinFee,Align.twoBill]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.unaryFilter_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.pairFilter_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.onAdd_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.onPair_eq
