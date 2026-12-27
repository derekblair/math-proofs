import URMCodeRaw

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Routing (raw spanBits spanBits_eq)
open Sequential (pull pull_spec record)
variable {b q d : ℕ} {E : Type} [Fintype E] (a : Fin b → Bool) (f : Fin q ≃ E)

/-- Even on a short string the field reader never increases the length.
Consuming the preceding marker therefore gives strict progress. -/
theorem pull_shorter (w : ℕ) (s : List Bool) : (pull w s).rest.length ≤ s.length := by
  induction w generalizing s with
  | zero => exact le_rfl
  | succ w ih =>
    change (pull w s.tail).rest.length ≤ s.length
    exact (ih s.tail).trans (by cases s <;> simp)

structure Packet (α : Type) where
  value : α
  bits : List Bool
  rest : List Bool
  reads : ℕ

/-- Split a single fetch into the original payload for copying and
the fixed word projections for admission. -/
def takeWords (n d : ℕ) (s : List Bool) : Packet (Fin n → Bus d) :=
  let p := (raw d).vector n
  let h := pull (spanBits d n) s
  ⟨p.parse h.value,List.ofFn h.value,h.rest,h.reads⟩

theorem takeWords_shorter (n d : ℕ) (s : List Bool) :
    (takeWords n d s).rest.length < (true :: s).length :=
  Nat.lt_succ_of_le (pull_shorter (spanBits d n) s)

/-- The compact reader alone converts the words to a bounded code. -/
def packet (d : ℕ) (s : List Bool) : Packet (Code (Pins a E)) :=
  let h := takeWords (b+q) d s
  ⟨unpack a f h.value,h.bits,h.rest,h.reads⟩

theorem packet_shorter (d : ℕ) (s : List Bool) :
    (packet a f d s).rest.length < (true :: s).length :=
  takeWords_shorter (b+q) d s

variable [DecidableEq E]

theorem takeWords_eq (d : ℕ) (c : Code (Pins a E)) (s : List Bool) :
    let bits := payload (encodeStrip d (layout a f) c)
    takeWords (b+q) d (bits ++ s) = ⟨fields a f d c,bits,s,(b+q)*d⟩ := by
  simp only [payload_eq,record,takeWords,pull_spec,Routing.Layout.recover]
  congr 1
  exact spanBits_eq _ _

theorem packet_eq (fit : Fintype.card (Pins a E) < 2^d)
    (c : Code (Pins a E)) (s : List Bool) :
    let bits := payload (encodeStrip d (layout a f) c)
    packet a f d (bits ++ s) = ⟨c,bits,s,(b+q)*d⟩ := by
  simp only [packet,takeWords_eq,unpack_fields a f fit]

theorem payload_length (d : ℕ) (c : Code (Pins a E)) :
    (payload (encodeStrip d (layout a f) c)).length = (b+q)*d := by
  rw [payload_eq,record,List.length_ofFn,spanBits_eq]

theorem framed_cons (d : ℕ) (c : Code (Pins a E)) (cs : List (Code (Pins a E))) :
    framed a f d (c::cs) =
      true :: (payload (encodeStrip d (layout a f) c) ++ framed a f d cs) := rfl

theorem streamSize_succ (h d n : ℕ) :
    streamSize h d (n+1) = streamSize h d n + h*d + 1 := by
  unfold streamSize
  rw [Nat.succ_mul]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pull_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.packet_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.packet_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.payload_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.framed_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.streamSize_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.takeWords_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.takeWords_eq
