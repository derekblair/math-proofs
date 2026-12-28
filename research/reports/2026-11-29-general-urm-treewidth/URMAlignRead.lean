import URMAlignLayout

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits Routing
open Sequential.HeadTape (restore restore_eq)
open Sequential.Serial.Memory.Frame (marks)

/-- Counts are supplied, as in the proposal router. A test and
a pop per bit, including coverage, both endpoints and the sign. -/
def skipBits : ℕ → List Bool → ℕ → List Bool × ℕ
  | 0, s, p => (s,p+1)
  | _+1, [], p => ([],p+2)
  | i+1, _::xs, p => skipBits i xs (p+4)

theorem skip_eq (xs s : List Bool) (p : ℕ) :
    skipBits xs.length (xs ++ s) p = (s,p+4*xs.length+1) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.cons_append,skipBits,ih]
    congr 1 <;> omega

/-- Push one enable per occurrence before restoring a reversed bag. -/
def extendMask : ℕ → List Bool → ℕ → List Bool × ℕ
  | 0, s, p => (s,p+1)
  | i+1, s, p => extendMask i (true::s) (p+3)

theorem extendMask_eq (i : ℕ) (s : List Bool) (p : ℕ) :
    extendMask i s p = (marks i ++ s,p+3*i+1) := by
  induction i generalizing s p with
  | zero => rfl
  | succ i ih =>
    have e : marks (i+1) = marks i ++ [true] := List.replicate_succ'
    rw [extendMask,ih,e,List.append_assoc,List.singleton_append]
    congr 1 <;> omega

def enable (q : ℕ) (xs : List Bool) :=
  let u := extendMask q [] 0
  restore xs u.1 u.2

theorem enable_eq {b : ℕ} (a : Fin b → Bool) (q : ℕ) :
    enable q (List.ofFn a).reverse = ((positions b q).map (live a),3*q+5*b+2) := by
  simp only [enable,extendMask_eq,List.append_nil,restore_eq,List.reverse_reverse,
    List.length_reverse,List.length_ofFn,mask_eq]
  congr 1 <;> omega

/-- Reuse the proposal word reader, keeping just its main output.
The other two turns are still charged. -/
def readRanks (l w : ℕ) :=
  Offer.block w false false (fun s => ⟨[],[],[],s,0⟩) l

theorem readRanks_eq {l w : ℕ} (x : Fin l → Bus w) (s : List Bool) :
    readRanks l w (Sequential.frames (raw w) x ++ s) =
      ⟨(List.ofFn x).map List.ofFn,[],[],s,l*(25*w+5)+1⟩ := by
  have h := Offer.block_eq false false (fun u => ⟨[],[],[],u,0⟩) (List.ofFn x) s
  simpa only [readRanks,List.length_ofFn,payload_frames,List.append_nil,
    Bool.false_eq_true,if_false,zero_add] using h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.skip_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.extendMask_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.enable_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.readRanks_eq
