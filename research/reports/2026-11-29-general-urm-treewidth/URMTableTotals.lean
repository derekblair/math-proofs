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
lengths, raw framing, two sums over probed records and the old
comparison counts are required. No query simulation occurs on the
right. The constants include the two initial stops. -/
theorem gather_prices (xs : Rows (State b) R) :
    let raw := xs.map Prod.fst
    let z := gatherTape raw
    let ys := mapKeys labelOf xs
    let p := comparisons ys
    let g := collectGates ys
    let h := collectionSum markedSize ys
    let t := collectionSum tagSize ys
    let r := (pack raw).length
    let l := (pack ((collect ys).map Prod.fst)).length
    z.traffic + 2*p + 4*xs.length + 6 = 6*r + 4*h + 2*g + 3*l ∧
    2*z.control + 8 = 2*checks raw + 2*t + 9*p + 4*h + 3*g +
      6*r + 2*xs.length + 2*l + 2*(collect ys).length := by
  induction xs with
  | nil =>
    simp only [mapKeys,List.map_nil,gather_nil,pack,checks,collect,comparisons,
      collectGates,collectionSum,List.length_cons,List.length_nil]
    constructor <;> omega
  | cons y xs ih =>
    obtain ⟨u,x⟩ := y
    let ys := mapKeys labelOf xs
    have cons : mapKeys labelOf ((u,x)::xs) = (labelOf u,x)::ys := rfl
    have same : (encodeKey (labelOf u)).length = (encodeKey u).length := by
      simp only [encodeKey,tag_length,List.length_ofFn] <;> rfl
    obtain ⟨beforeBits,beforeTests⟩ := ih
    obtain ⟨bits,tests⟩ := place_prices (labelOf u) x (collect ys)
    simp only [cons,List.map_cons,gather_cons,gathered_rows,pack,checks,comparisons,
      collectGates,collectionSum,collect,List.length_cons,List.length_append]
    simp only [ys] at bits tests ⊢
    constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gathered_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gather_prices
