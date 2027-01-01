import URMCodeDensity

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Finset
variable {E : Type} {b q : ℕ} (a : Fin b → Bool) (f : Fin q ≃ E)

theorem address_injective : Function.Injective (address a f) := by
  intro i j h
  have x := (coordinate_iff a f (address a f i) i).mpr rfl
  have y := (coordinate_iff a f (address a f i) j).mpr h
  exact Option.some.inj (x.symm.trans y)

theorem live_address (x : Token b q) :
    live a x = true ↔ ∃ i, address a f i = x := by
  constructor
  · cases x with
    | inl x =>
      intro h
      exact ⟨.inl ⟨x,h⟩,rfl⟩
    | inr j =>
      intro _
      exact ⟨.inr (f j),congrArg Sum.inr (f.symm_apply_apply j)⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | inl x => exact x.property
    | inr _ => rfl

/-- Evaluate every test. A complement and an OR let a disabled position
pass independently of its data. The running conjunction costs one more. -/
def maskedAll (test : Token b q → Output Bool) : Output Bool :=
  checkAll (fun x =>
    let h := test x
    ⟨Bool.xor (live a x) true || h.value,h.gates+2⟩) (positions b q)

theorem maskedAll_iff (test : Token b q → Output Bool) :
    (maskedAll a test).value = true ↔ ∀ i, (test (address a f i)).value = true := by
  have full (x : Token b q) : x ∈ positions b q :=
    List.mem_toFinset.mp (by rw [(positions_spec b q).2.1]; exact mem_univ _)
  have pass (x y : Bool) : (Bool.xor x true || y) = true ↔ (x = true → y = true) := by
    cases x <;> cases y <;> decide
  simp only [maskedAll,checkAll_iff _ _ full,pass]
  constructor
  · exact fun h i => h _ ((live_address a f _).mpr ⟨i,rfl⟩)
  · intro h x hx
    obtain ⟨i,rfl⟩ := (live_address a f x).mp hx
    exact h i

theorem maskedAll_gates (test : Token b q → Output Bool) (k : ℕ)
    (cost : ∀ x, (test x).gates = k) :
    (maskedAll a test).gates = (b+q)*(k+2+1) := by
  rw [← (positions_spec b q).2.2]
  unfold maskedAll
  apply checkAll_gates
  intro x
  exact congrArg (fun t => t+2) (cost x)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.address_injective
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.live_address
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.maskedAll_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.maskedAll_gates
