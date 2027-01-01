import URMAlignChild

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits
open Sequential.Serial (duplicate_eq forkFee)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy portCopy_eq)

/-- A header test plus one mask pop. Word list spines and
attachment of a word to a record are grouped. -/
def probes : List Bool → List (List Bool) → List Probe × ℕ
  | x::xs, u::us =>
    let t := probes xs us
    (⟨x,u⟩::t.1,t.2+4)
  | _, _ => ([],1)

/-- A separate mask pop and header test on each input. -/
def slots : List Bool → List Bool → List (List Bool) → List (List Bool) → List Slot × ℕ
  | x::xs, y::ys, u::us, v::vs =>
    let t := slots xs ys us vs
    (⟨x,y,u,v⟩::t.1,t.2+8)
  | _, _, _, _ => ([],2)

variable {b n m d : ℕ} (a : Fin b → Bool) (p : Canon.Pins b n m) (z : Token b m → Bus d)

theorem probes_eq (xs : List (Token b m)) :
    probes (xs.map (live a)) (xs.map (fun i => List.ofFn (z i))) =
      (xs.map (probe (live a) z),4*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,probes,ih,List.length_cons]
    congr 1 <;> first | rfl | omega

theorem slots_eq (xs : List (Token b m)) :
    slots (xs.map (live a)) (xs.map (live (flags p)))
        (xs.map (fun i => List.ofFn (Canon.rankBus p i))) (xs.map (fun i => List.ofFn (z i))) =
      (xs.map (slot a p z),8*xs.length+2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,slots,ih,List.length_cons]
    congr 1 <;> first | rfl | omega

/-- For the left child both enables are the same. Make the
second tape before consuming either one. -/
def leftSlots (xs : List Bool) (us vs : List (List Bool)) :=
  let c := portCopy xs
  let r := slots c.kept c.made us vs
  (r.1,c.extra+r.2)

theorem leftSlots_eq :
    leftSlots ((positions b m).map (live (flags p)))
        ((positions b m).map (fun i => List.ofFn (Canon.rankBus p i)))
        ((positions b m).map (fun i => List.ofFn (z i))) =
      ((positions b m).map (slot (flags p) p z),forkFee (b+m)+(8*(b+m)+2)) := by
  simp only [leftSlots,portCopy_eq,duplicate_eq,slots_eq (flags p) p z,
    List.length_map,(positions_spec b m).2.2]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.probes_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.slots_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.leftSlots_eq
