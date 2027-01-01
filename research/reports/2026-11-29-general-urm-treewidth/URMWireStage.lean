import URMWireRank
import URMStoragePorts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
open KeyBits Routing CodeGen CodeGen.Roster
open Sequential (frames frames_length)
open Sequential.Serial (forkFee duplicate_eq)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy portCopy_eq)

variable {b n m : ℕ}

def payload (s : Row b n m) := List.ofFn ((rowField b n m).bits s)

def columns (s : Row b n m) :=
  let w := fieldWidth b n m
  let p := Canon.pins s
  frames (raw (w+w)) p.2.2.1 ++ Emit.maskBits p.2.2.2.1

def ranks (s : Row b n m) :=
  frames (raw (fieldWidth b n m)) (Canon.pins s).2.2.2.2

def gap (m w : ℕ) := m*(w+w)+m

theorem columns_length (s : Row b n m) :
    (columns s).length = gap m (fieldWidth b n m) := by
  simp only [columns,Emit.mask_record,List.length_append,frames_length,mul_one,gap]

theorem payload_eq (s : Row b n m) :
    payload s = List.ofFn s.1 ++ (List.ofFn s.2.1 ++ (columns s ++ ranks s)) := by
  have h := Align.payload_split (b := b) (n := n) (m := m) ((rowField b n m).bits s)
  have mask (a : Bus b) : Emit.maskBits (fun i _ => a i) = List.ofFn a := by
    rw [Emit.maskBits,indices,List.map_ofFn] <;> rfl
  simp only [Canon.parse_row,Align.middle,List.append_assoc] at h
  change payload s = Emit.maskBits (fun i _ => s.1 i) ++
    (Emit.maskBits (fun i _ => s.2.1 i) ++ _) at h
  rw [mask,mask] at h
  simpa only [columns,ranks,List.append_assoc] using h

structure Stage where
  kept : List Bool
  a : List Bool
  c : List Bool
  a' : List Bool
  c' : List Bool
  spare : List Bool
  next : List Bool
  body : List Bool
  work : ℕ

/-- Keep the entire payload on its original head. Three copies
of each mask serve two independent taps and an update. -/
def stage (b : ℕ) (xs : List Bool) : Stage :=
  let f := portCopy xs
  let a := Offer.word b f.made
  let c := Offer.word b a.rest
  ⟨f.kept,a.main,c.main,a.first,c.first,a.second,c.second,c.rest,f.extra+a.work+c.work⟩

def setup (b n m : ℕ) := forkFee (rowWidth b n m)+(25*b+4)+(25*b+4)

theorem stage_eq (s : Row b n m) :
    let a := List.ofFn s.1
    let c := List.ofFn s.2.1
    stage b (payload s) =
      ⟨payload s,a,c,a,c,a,c,columns s ++ ranks s,setup b n m⟩ := by
  have size : (payload s).length = rowWidth b n m := List.length_ofFn
  simp only [stage,portCopy_eq,duplicate_eq,size,setup]
  simp only [payload_eq,Offer.word_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.columns_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.payload_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.stage_eq
