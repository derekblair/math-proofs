import URMTableInsert

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon URMChoice
variable {b : ℕ} {R : Type}

/-- Sum a record statistic on exactly the prefix inspected by insertion. -/
def probeSum (f : State b → ℕ) (u : State b) : Rows (State b) R → ℕ
  | [] => 0
  | (v,_)::xs => f v + if u = v then 0 else probeSum f u xs

def markedSize (v : State b) := (encodeKey v).length+1
def tagSize (v : State b) := tagChecks (payload v)

theorem equalKey_gates (u v : State b) :
    (equalKey u v).gates = 2*min (encodeKey u).length (encodeKey v).length+1 := by
  simp only [equalKey,different_cost]

variable [CommRing R]

/-- Recover both counters without tracking the query head. Every
paired bit contributes two comparison gates. The increase in table
length accounts for the extra pass on a miss. -/
theorem place_prices (u : State b) (x : Value R) (xs : Rows (State b) R) :
    let src := pack (xs.map Prod.fst)
    let dst := put u x xs
    let z := place b (encodeKey u) src
    let q := (encodeKey u).length
    let p := probes u xs
    let h := probeSum markedSize u xs
    let t := probeSum tagSize u xs
    let g := scanGates u (xs.map Prod.fst)
    let l := (pack (dst.map Prod.fst)).length
    z.traffic + 2*p + 3*src.length = 4*h + 2*g + 4*q + 3*l ∧
    2*z.control + 2*src.length + 2*xs.length =
      2*t + 9*p + 4*h + 3*g + 6*(q+1) + 2 + 2*l + 2*dst.length := by
  induction xs with
  | nil =>
    simp only [List.map_nil,pack,place_stop,put,List.map_cons,List.length_cons,
      List.length_nil,List.length_append,probes,probeSum,scanGates]
    constructor <;> omega
  | cons y ys ih =>
    obtain ⟨v,w⟩ := y
    obtain ⟨traffic,control⟩ := ih
    by_cases e : u = v
    · simp only [List.map_cons,pack,place_row,put,probes,probeSum,scanGates,
        equalKey_iff,if_pos e,markedSize,tagSize,equalKey_gates,
        List.length_cons,List.length_append]
      constructor <;> omega
    · simp only [List.map_cons,pack,place_row,put,probes,probeSum,scanGates,
        equalKey_iff,if_neg e,markedSize,tagSize,equalKey_gates,
        List.length_cons,List.length_append]
      constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.equalKey_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.place_prices
