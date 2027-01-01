import URMTableProbePrice
import URMTableStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Producer URMChoice
variable {b : ℕ} {R : Type} [CommRing R]

/-- In the reference order each query searches the collected suffix. -/
def collectionSum (f : State b → ℕ) : Rows (State b) R → ℕ
  | [] => 0
  | (u,_)::xs => collectionSum f xs + probeSum f u (collect xs)

theorem gathered_rows (xs : Rows (State b) R) :
    (gatherTape (xs.map Prod.fst)).value = pack ((collect (mapKeys labelOf xs)).map Prod.fst) := by
  rw [(gather_eq _).1,distinct_spec]

/-- A second way to compute the metered collection costs. Only
lengths, raw framing, the total marked length probed and the old
comparison counts are required. The probed tags need no separate
sum. The constants include the two initial stops. -/
theorem gather_prices (xs : Rows (State b) R) :
    let raw := xs.map Prod.fst
    let z := gatherTape raw
    let ys := mapKeys labelOf xs
    let p := comparisons ys
    let g := collectGates ys
    let h := collectionSum markedSize ys
    let r := (pack raw).length
    let l := (pack ((collect ys).map Prod.fst)).length
    z.traffic + 2*p + 4*xs.length + 6 = 6*r + 4*h + 2*g + 3*l ∧
    2*z.control + 8 = 2*checks raw + 5*p + 6*h + g +
      6*r + 2*xs.length + 2*l + 2*(collect ys).length := by
  induction xs with
  | nil =>
    simp only [mapKeys,List.map_nil,gather_nil,pack,checks,collect,comparisons,
      collectGates,collectionSum,List.length_cons,List.length_nil]
    constructor <;> omega
  | cons y xs ih =>
    obtain ⟨u,x⟩ := y
    have cons : mapKeys labelOf ((u,x)::xs) = (labelOf u,x)::mapKeys labelOf xs := rfl
    have same : (encodeKey (labelOf u)).length = (encodeKey u).length := by
      simp only [encodeKey,tag_length,List.length_ofFn] <;> rfl
    obtain ⟨beforeBits,beforeTests⟩ := ih
    obtain ⟨bits,tests⟩ := place_prices (labelOf u) x (collect (mapKeys labelOf xs))
    simp only [cons,List.map_cons,gather_cons,gathered_rows,pack,checks,comparisons,
      collectGates,collectionSum,collect,List.length_cons,List.length_append]
    constructor <;> omega

/-- Eliminate the probed length as well. Given the transfer meter,
the control meter can be checked with the list collector and just
the framing and lengths of the input and output. -/
theorem gather_control (xs : Rows (State b) R) :
    let raw := xs.map Prod.fst
    let z := gatherTape raw
    let ys := mapKeys labelOf xs
    let l := (pack ((collect ys).map Prod.fst)).length
    4*z.control + 4*collectGates ys + 6*(pack raw).length + 5*l =
      3*z.traffic + 4*checks raw + 16*comparisons ys + 16*xs.length +
        4*(collect ys).length + 2 := by
  obtain ⟨bits,tests⟩ := gather_prices xs
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gathered_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gather_prices
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gather_control
