import URMCodeClock
import URMCodeTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Routing (raw spanBits_eq)
open Sequential (Readout fetch fetch_record record frames frames_cons emit_spec)
variable {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Fin b → Bool) (f : Fin q ≃ E)

/-- Serialize the actual register buses in order, dropping the enables. -/
def payload (xs : Strip d) : List Bool :=
  (xs.map Prod.snd).flatMap List.ofFn

theorem payload_frames (n : ℕ) (x : Fin n → Bus d) :
    (List.ofFn x).flatMap List.ofFn = frames (raw d) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.flatMap_cons,frames_cons,ih] <;> rfl

theorem payload_eq (d : ℕ) (c : Code (Pins a E)) :
    payload (encodeStrip d (layout a f) c) =
      record ((raw d).vector (b+q)) (fields a f d c) := by
  have eq : (encodeStrip d (layout a f) c).map Prod.snd =
      (keyList (layout a f) c).map (digits d) := by
    rw [encodeStrip,keyList,List.map_map,List.map_map] <;> rfl
  rw [payload,eq,keyList_eq,List.map_ofFn,payload_frames] <;> rfl

/-- A true bit introduces a record. A false bit ends the batch.
This distinguishes no records from one empty record. -/
def marked : List (Strip d) → List Bool
  | [] => [false]
  | x::xs => true :: (payload x ++ marked xs)

def streamSize (h d n : ℕ) := n*(h*d+1)+1

theorem marked_length (d : ℕ) (cs : List (Code (Pins a E))) :
    (marked (cs.map (encodeStrip d (layout a f)))).length =
      streamSize (b+q) d cs.length := by
  induction cs with
  | nil => simp [marked,streamSize]
  | cons c cs ih =>
    simp only [List.map_cons,marked,List.length_cons,List.length_append,ih,payload_eq,
      record,List.length_ofFn,spanBits_eq,streamSize,Nat.succ_mul]
    omega

/-- The bit length supplies structural fuel. The reader only uses
the marker at the current position to decide whether to fetch. -/
def readMarked (d : ℕ) : ℕ → List Bool → Readout (List (Code (Pins a E)))
  | 0, s => ⟨[],s,0⟩
  | n+1, [] => ⟨[],[],0⟩
  | n+1, false::s => ⟨[],s,1⟩
  | n+1, true::s =>
    let h := fetch ((raw d).vector (b+q)) s
    let t := readMarked d n h.rest
    ⟨unpack a f h.value :: t.value,t.rest,t.reads+h.reads+1⟩

theorem read_marked (fit : Fintype.card (Pins a E) < 2^d)
    (cs : List (Code (Pins a E))) (s : List Bool) (fuel : ℕ) (room : cs.length < fuel) :
    readMarked a f d fuel (marked (cs.map (encodeStrip d (layout a f))) ++ s) =
      ⟨cs,s,streamSize (b+q) d cs.length⟩ := by
  induction cs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ n => simp [marked,readMarked,streamSize]
  | cons c cs ih =>
    rw [List.length_cons] at room
    cases fuel with
    | zero => omega
    | succ n =>
      have tail := ih n (by omega)
      have price : streamSize (b+q) d cs.length + (b+q)*d + 1 =
          streamSize (b+q) d (cs.length+1) := by
        rw [streamSize,streamSize,Nat.succ_mul]
        omega
      simp only [List.map_cons,marked,List.cons_append,List.append_assoc,payload_eq,
        readMarked,fetch_record,tail,unpack_fields a f fit,spanBits_eq,price,List.length_cons]

/-- Reuse the writer's bit count as fuel. There is no preliminary
scan of the input, and the reader needs no record count. -/
def ship (xs : List (Strip d)) :=
  let w := Sequential.emit [] (marked xs)
  let r := readMarked a f d w.2 w.1
  (r.value,w.2+r.reads)

theorem ship_eq (fit : Fintype.card (Pins a E) < 2^d) (cs : List (Code (Pins a E))) :
    ship a f (cs.map (encodeStrip d (layout a f))) =
      (cs,2*streamSize (b+q) d cs.length) := by
  have room : cs.length < streamSize (b+q) d cs.length := by
    rw [streamSize,Nat.mul_succ]
    omega
  have h := read_marked a f fit cs [] _ room
  simp only [ship,emit_spec,h,marked_length,two_mul]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.payload_frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.payload_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.marked_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.read_marked
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.ship_eq
