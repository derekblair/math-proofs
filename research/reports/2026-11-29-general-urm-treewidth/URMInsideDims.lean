import URMFrameCapacity

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits

def seedCells (s : Seed) := s.slots.length+s.word.length+s.fuel.length

/-- There are only pushes on the three destinations. The last
occupancy includes all fifteen new bits per input mark. -/
theorem seedCells_eq (bs : List Bool) (s : Seed) :
    seedCells (seed bs s) = seedCells s+15*bs.length := by
  induction bs generalizing s with
  | nil => simp only [seed,seedCells,List.length_nil,mul_zero,add_zero]
  | cons x bs ih =>
    rw [seed,ih]
    simp only [seedCells,seven,List.length_cons]
    omega

/-- The quotient returned at the end of a pass includes the initial
stop and all earlier outputs. No output is popped inside the pass. -/
theorem quotient_grows : ∀ s q : List Bool, q.length ≤ (WidthBank.halve s q).quotient.length
  | [], _ => le_rfl
  | false::_, _ => le_rfl
  | [true], _ => le_rfl
  | true::false::_, _ => le_rfl
  | true::true::s, q => by
    have h := quotient_grows s (true::q)
    rw [WidthBank.halve]
    exact (Nat.le_succ q.length).trans h

/-- Count the entire new quotient, including the stop, and a depth
mark on each active pass. Even consumed quotient cells remain charged.
The final discard of unused fuel only pops. -/
def depthPushes : List Bool → List Bool → ℕ
  | [], _ => 0
  | _::f, true::s =>
    let z := WidthBank.halve (true::s) [false]
    1+z.quotient.length+depthPushes f z.quotient
  | _::_, _ => 0

theorem depthPushes_le (k n : ℕ) :
    depthPushes (marks k) (tag n []) ≤ 3*n := by
  induction k generalizing n with
  | zero => simp [marks,depthPushes]
  | succ k ih =>
    cases n with
    | zero => simp only [marks_succ,tag,depthPushes,mul_zero,le_refl]
    | succ n =>
      have eq : WidthBank.halve (true::tag n []) [false] =
          ⟨decide ((n+1)%2 = 1),[],tag ((n+1)/2) [],WidthBank.passCost (n+1)⟩ := by
        simpa only [zero_add,tag] using WidthBank.halve_eq (n+1) 0 [] []
      have tail := ih ((n+1)/2)
      rw [marks_succ,tag,depthPushes,eq]
      simp only [tag_length,List.length_nil]
      omega

def capacityCells (bs : List Bool) :=
  let s := prepare bs
  seedCells s + depthPushes s.fuel s.word

theorem capacityCells_le (b : ℕ) :
    capacityCells (marks b) ≤ 36*b+6 := by
  have half := depthPushes_le (7*b+1) (7*b+1)
  rw [capacityCells,prepare_eq]
  simp only [seedCells,tag_length,marks,List.length_replicate,
    List.length_nil] at half ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.seedCells_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.quotient_grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.depthPushes_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.capacityCells_le
