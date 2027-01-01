import URMDirectPair
import URMDirectTags

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker.Producer CodeGen.Roster
open Sequential.Serial.Memory
variable {b : ℕ} (a : Param b) (w n m : ℕ) (c d : Clock b)

def joining (l r : Tree b) (s : Source (keys m l)) (t : Source (keys m r)) (z : Bank) : Layer b :=
  let g := rows_good m r
  let y := repeatable c s (rows_good m l) (inner a w n m g)
    (model a w n m g) (inner_eq a w n m g) ((z,0),d,t)
  ((y.1.1.1.1,y.1.2+y.1.1.1.2),y.2.1,y.1.1.2.1)

theorem joining_eq (l r : Tree b) (s : Source (keys m l)) (t : Source (keys m r)) (z : Bank) :
    joining a w n m c d l r s t z =
      ((cross s t (rows_good m l) (rows_good m r) (emitJoin w n m) z,
        pairCost a.val (keys m l) (keys m r)),c,d) := by
  have fold := TableTape.Child.scan_eq
    (crossStep (rows_good m r) (emitJoin w n m)) (z,t) (keys m l) [] s.val.val
    (source_valid s (rows_good m l)) (source_eq s) (rows_good m l)
  simp only [joining,repeatable_eq,model_eq,zero_add,← pair_fee,frames,cross,fold,cross_fold]

/-- Only edge and forget need frames in addition to the earlier
sweep. Both consume the deposited bus directly. -/
def extra (m : ℕ) : Tree b → ℕ
  | .drop _ t | .edge _ _ _ _ _ t => frames (keys m t)
  | _ => 0

def price (m : ℕ) (t : Tree b) :=
  CodeGen.Roster.scheduled a.val m t + Wire.guardFees m t + extra m t

variable (i : Fin b) (t : Tree b) (s : Source (keys m t))

def forgettingFrom (xs : List Bool) (h : xs = KeyBits.tag i.val []) (z : Bank) :=
  tagPass c d s (rows_good m t) xs (dropping w n m i) (emitForget w n m i)
    (fun u => Wire.forgetFee b u.1 u.2.1 i.val) (dropping_eq w n m i xs h) z

def branchingFrom (j : Fin b) (e : Bus w) (xs : List Bool) (h : xs = Wire.tags i j) (z : Bank) :=
  tagPass c d s (rows_good m t) xs (edging w n m i e j) (decideEdge n m e i j)
    (fun u => Wire.pairFee b u.1 u.2.1 i.val j.val) (edging_eq w n m i e j xs h) z

theorem forgettingFrom_eq (xs : List Bool) (h : xs = KeyBits.tag i.val []) (z : Bank) :
    forgettingFrom w n m c d i t s xs h z =
      ((single s (rows_good m t) (emitForget w n m i) z,price a m (.drop i t)),c,d) := by
  rw [forgettingFrom,tagPass_eq,h]
  simp only [KeyBits.tag_length,List.length_nil,add_zero,price,CodeGen.Roster.scheduled,
    Wire.guardFees,extra,zero_add,add_comm (frames _)] <;> rfl

theorem branchingFrom_eq (j : Fin b) (e : Bus w) (xs : List Bool) (h : xs = Wire.tags i j)
    (z : Bank) :
    branchingFrom w n m c d i t s j e xs h z =
      ((single s (rows_good m t) (decideEdge n m e i j) z,
        price a m (.edge i j false true 0 t)),c,d) := by
  rw [branchingFrom,tagPass_eq,h]
  simp only [Wire.tags,KeyBits.tag_length,List.length_nil,add_zero,price,CodeGen.Roster.scheduled,
    Wire.guardFees,extra,zero_add,add_comm (frames _)] <;> rfl

def forgetting (z : Bank) :=
  forgettingFrom w n m c d i t s (KeyBits.tag i.val []) rfl z

def branching (j : Fin b) (e : Bus w) (z : Bank) :=
  branchingFrom w n m c d i t s j e (Wire.tags i j) rfl z

theorem forgetting_eq (z : Bank) :
    forgetting w n m c d i t s z =
      ((single s (rows_good m t) (emitForget w n m i) z,price a m (.drop i t)),c,d) :=
  forgettingFrom_eq a w n m c d i t s _ rfl z

theorem branching_eq (j : Fin b) (e : Bus w) (z : Bank) :
    branching w n m c d i t s j e z =
      ((single s (rows_good m t) (decideEdge n m e i j) z,
        price a m (.edge i j false true 0 t)),c,d) :=
  branchingFrom_eq a w n m c d i t s j e _ rfl z

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.joining_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.forgettingFrom_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.branchingFrom_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.forgetting_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.branching_eq
