import URMTableSpace
import URMTableRawStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
open KeyBits KeyBits.Canon URMChoice
variable {b : ℕ} {R : Type} [CommRing R]

/-- Marker, tags and carries cost exactly one more decision than
the number of bits popped, once per row. The stop has no carry. -/
theorem controls (xs : List (State b)) :
    checks xs + (xs.map carries).sum = (pack xs).length + xs.length := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [checks,tagChecks,payload,pack,List.length_cons,List.length_append,
      encodeKey,tag_length,List.length_ofFn,List.map_cons,List.sum_cons,carries]
    omega

theorem stack_tests (xs : List (State b)) (good : ∀ u ∈ xs, Good (labelOf u)) :
    let w := pile xs [false]
    checks xs + (stack b w).tests = w.1.length + xs.length := by
  have p := pile_length xs [false]
  simp only [List.length_cons,List.length_nil] at p
  simp only [stack_eq xs good,controls]
  omega

/-- The actual combined decision count can be reconstructed
without any record dimensions or total probed length. -/
theorem stack_control (xs : Rows (State b) R) (good : Sound (mapKeys labelOf xs)) :
    let raw := xs.map Prod.fst
    let w := pile raw [false]
    let z := stack b w
    let ys := mapKeys labelOf xs
    let l := (pack ((collect ys).map Prod.fst)).length
    4*(z.value.value.control+z.tests) + 4*collectGates ys + 2*w.1.length + 5*l =
      3*z.value.value.traffic + 16*comparisons ys + 20*xs.length + 4*(collect ys).length + 2 := by
  have ok : ∀ u ∈ xs.map Prod.fst, Good (labelOf u) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    exact good (labelOf p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have len := pile_length (xs.map Prod.fst) [false]
  have raw := controls (xs.map Prod.fst)
  have old := gather_control xs
  simp only [List.length_map,List.length_cons,List.length_nil] at len raw
  simp only [stack_eq _ ok,wordStack_eq xs good]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.controls
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.stack_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.stack_control
