import URMForestNumbered

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
variable {b n m : ℕ} (s : Row b n m) (x y : Fin b)

/-- An active vertex may leave the bag only after it has been covered. -/
def dropGuard : Output Bool :=
  ⟨Bool.xor (s.1 x) true || s.2.1 x,2⟩

theorem dropGuard_iff :
    (dropGuard s x).value = true ↔ (s.1 x = true → s.2.1 x = true) := by
  have pass (a c : Bool) : (Bool.xor a true || c) = true ↔ (a = true → c = true) := by
    cases a <;> cases c <;> decide
  exact pass (s.1 x) (s.2.1 x)

theorem dropGuard_gates : (dropGuard s x).gates = 2 := rfl

variable (take : Bool) (d : ℕ)

/-- For fixed slots x and y, incident positions are wiring constants.
Keep the active bit separate because a skip on an inactive pair
copies the input row. Compute the new coverage even on a rejection. -/
def edgeGuard : Output (Bool × Bool × (Fin b → Bool)) :=
  let same := equalWord (digits d (vertexRank s x)) (digits d (vertexRank s y))
  let free := Bool.xor (s.2.1 x || s.2.1 y) true
  let ok := Bool.xor take true || (free && same.value)
  let next := fun i : Fin b => s.2.1 i || (take && decide (i = x ∨ i = y))
  ⟨(s.1 x && s.1 y,ok,next),same.gates + 6 + b*2⟩

theorem edgeGuard_spec (hx : vertexRank s x < 2^d) (hy : vertexRank s y < 2^d) :
    let z := edgeGuard s x y take d
    (z.value.1 = true ↔ Edge.Active s x y) ∧
    (z.value.2.1 = true ↔ Edge.Permitted s x y take) ∧
    z.value.2.2 = Edge.covered s x y take := by
  have same : (equalWord (digits d (vertexRank s x)) (digits d (vertexRank s y))).value = true ↔
      vertexRank s x = vertexRank s y := by
    rw [equalWord_spec]
    constructor
    · intro h
      have eq := congrArg (number d) h
      rw [number_digits _ _ hx,number_digits _ _ hy] at eq
      exact eq
    · exact congrArg (digits d)
  have allowed (t a c r : Bool) :
      (Bool.xor t true || (Bool.xor (a || c) true && r)) = true ↔
        (t = true → a = false ∧ c = false ∧ r = true) := by
    cases t <;> cases a <;> cases c <;> cases r <;> decide
  refine ⟨?_,?_,rfl⟩
  · simp only [edgeGuard,Edge.Active,Bool.and_eq_true]
  · simp only [edgeGuard,Edge.Permitted,allowed,same]

/-- One activity gate, five gates around the rank test (two for NOR,
one AND, a complement and an OR), then two gates per covered slot. -/
def guardPrice (b d : ℕ) := (2*d+1) + 6 + b*2

theorem edgeGuard_gates :
    (edgeGuard s x y take d).gates = guardPrice b d := by
  simp only [edgeGuard,equalWord_gates,guardPrice]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.dropGuard_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.dropGuard_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edgeGuard_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edgeGuard_gates
