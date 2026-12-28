import URMOfferPorts
import URMRosterDimensions

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits Routing
open Sequential (frames frames_length)
open Sequential.Serial.Ribbon (Lossless vector_lossless pair_lossless)
open Sequential.Serial.Memory.Frame (marks)

variable {b n m : ℕ}

def flags (p : Canon.Pins b n m) := fun i => p.1 i 0

def middle (p : Canon.Pins b n m) :=
  let w := fieldWidth b n m
  Emit.maskBits p.2.1 ++ (frames (raw (w+w)) p.2.2.1 ++ Emit.maskBits p.2.2.2.1)

def span (b m w : ℕ) := b + m*(w+w) + m

theorem middle_length (p : Canon.Pins b n m) :
    (middle p).length = span b m (fieldWidth b n m) := by
  simp only [middle,Emit.mask_record,List.length_append,frames_length,mul_one,span,Nat.add_assoc]

theorem raw_vector (d k : ℕ) : Lossless ((raw d).vector k) :=
  vector_lossless (p := raw d) (fun _ => rfl) k

/-- Lossless even for payloads that encode no valid state. -/
theorem payload_split (x : Bus (rowWidth b n m)) :
    let p := (Canon.layout b n m).parse x
    List.ofFn x = Emit.maskBits p.1 ++ (middle p ++ frames (raw (fieldWidth b n m)) p.2.2.2.2) := by
  intro p
  let w := fieldWidth b n m
  have same : (Canon.layout b n m).write p = x :=
    pair_lossless (raw_vector 1 b) (pair_lossless (raw_vector 1 b)
      (pair_lossless (raw_vector (w+w) m)
        (pair_lossless (raw_vector 1 m) (raw_vector w (b+m))))) x
  refine (congrArg List.ofFn same.symm).trans ?_
  simp only [Canon.layout,Layout.pair,Assembly.list_concat,middle,Emit.mask_record,
    frames,Sequential.record,List.append_assoc]

theorem mask_eq (a : Fin b → Bool) (q : ℕ) :
    List.ofFn a ++ marks q = (positions b q).map (live a) := by
  have h (k : ℕ) : List.ofFn (fun _ : Fin k => true) = marks k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.ofFn_succ,ih,Sequential.Serial.Memory.Frame.marks_succ]
  rw [Offer.positionMap]
  change List.ofFn a ++ marks q = List.ofFn a ++ List.ofFn (fun _ : Fin q => true)
  rw [h]

theorem flags_eq (p : Canon.Pins b n m) :
    Emit.maskBits p.1 = List.ofFn (flags p) := by
  rw [Emit.maskBits,indices,List.map_ofFn] <;> rfl

theorem ranks_eq (p : Canon.Pins b n m) :
    (List.ofFn p.2.2.2.2).map List.ofFn =
      (positions b m).map (fun i => List.ofFn (Canon.rankBus p i)) := by
  simp only [positions,List.map_ofFn,Function.comp_def,Canon.rankBus,Equiv.apply_symm_apply]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.middle_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.raw_vector
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.payload_split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.mask_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.flags_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.ranks_eq
