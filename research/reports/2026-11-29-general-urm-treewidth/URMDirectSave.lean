import URMDirectArchive
import URMSpoolExtent

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
open KeyBits (tag tag_length)
open Sequential.Serial.Memory.Frame (marks_succ marks_push)

/-- Both the terminating zero and all marks go onto the return
stack, each behind a continuation bit. One tested pop and two
pushes per source bit. The caller supplies the segment stop. -/
def saveTag : List Bool → List Bool → ℕ → Transfer
  | [], s, p => ⟨s,[],p+1⟩
  | false::xs, s, p => ⟨true::false::s,xs,p+7⟩
  | true::xs, s, p => saveTag xs (true::true::s) (p+7)

theorem saveTag_eq (i : ℕ) (xs s : List Bool) (p : ℕ) :
    saveTag (tag i xs) s p = ⟨cells (tag i []).reverse s,xs,p+7*(i+1)⟩ := by
  induction i generalizing s p with
  | zero => rfl
  | succ i ih =>
    rw [tag,saveTag,ih,tag,List.reverse_cons,cells_append]
    rw [show p+7+7*(i+1) = p+7*(i.succ+1) by omega] <;> rfl

/-- A word carries no stop. Shuttle one clock mark per payload
bit to the other head. Use the returned clock for the next word.
Charge two tested pops and three pushes, then one empty test. -/
def saveWord : List Bool → List Bool → List Bool → List Bool → ℕ → Transfer × List Bool
  | _::c, x::xs, s, d, p => saveWord c xs (true::x::s) (true::d) (p+12)
  | _, xs, s, d, p => (⟨s,xs,p+1⟩,d)

theorem saveWord_eq (a xs s d : List Bool) (p : ℕ) :
    saveWord (Sequential.Serial.Memory.Frame.marks a.length) (a ++ xs) s d p =
      (⟨cells a.reverse s,xs,p+12*a.length+1⟩,Sequential.Serial.Memory.Frame.marks a.length ++ d) := by
  induction a generalizing s d p with
  | nil => simp [Sequential.Serial.Memory.Frame.marks,saveWord,cells]
  | cons x a ih =>
    rw [List.length_cons,marks_succ,List.cons_append,saveWord,ih,marks_push,
      List.reverse_cons,cells_append,List.cons_append]
    rw [show p+12+12*a.length+1 = p+12*(a.length+1)+1 by omega] <;> rfl

def saveEdge (c xs s : List Bool) (p : ℕ) :=
  let x := saveTag xs (false::s) (p+2)
  let y := saveTag x.rest x.out x.cost
  let u := saveWord c y.rest (false::y.out) [] (y.cost+2)
  saveWord u.2 u.1.rest u.1.out [] u.1.cost

def saved (xs s : List Bool) := cells xs.reverse (false::s)

def names {k : ℕ} (e : Bus (k+1) × Bus (k+1)) := List.ofFn e.1 ++ List.ofFn e.2

theorem saveEdge_eq {k : ℕ} (e : Bus (k+1) × Bus (k+1)) (i j : ℕ)
    (xs s : List Bool) (p : ℕ) :
    saveEdge (Sequential.Serial.Memory.Frame.marks (k+1)) (tag i (tag j (List.ofFn e.1 ++ (List.ofFn e.2 ++ xs)))) s p =
      (⟨saved (names e) (saved (tag i (tag j [])) s),xs,
        p+7*(i+1+(j+1))+12*(2*(k+1))+6⟩,Sequential.Serial.Memory.Frame.marks (k+1)) := by
  have word (a : Bus (k+1)) (ys t : List Bool) (q : ℕ) :=
    saveWord_eq (List.ofFn a) ys t [] q
  simp only [List.length_ofFn,List.append_nil] at word
  have head := CodeGen.Emit.Feed.append_tag i (tag j [])
  simp only [saveEdge,saveTag_eq,word,saved,names,← head,List.reverse_append,cells_append]
  congr 1 <;> congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.saveTag_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.saveWord_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.saveEdge_eq
