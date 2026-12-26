import MathProofs.ATSPCore.TypedGates
import MathProofs.ATSPCore.CellSearch

/-! Recognition of a one-sided typed core for a fixed type map, with a program.
The rectangle and triangle tests are the generated typed oracle, and the search
below is the depth-first search and the cell program of any obstruction oracle.
A violation has at most four labels, so the charges use `L = 2`: at most
`(m+1) 4^m` nodes of `g+8n+12` ticks each, where `g` counts the gates of the
oracle, and at most `7n+7` cell steps per tick. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset Emit
open scoped Classical
open Cells

variable {V I T : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
  [DecidableEq T] {b : ℕ}

local notation "n₀" => Fintype.card V

omit [Fintype V] [Enum V] [DecidableEq V] [DecidableEq T] in
/-- The abstract violation is an obstruction map for cleanness. -/
theorem clear_obstructions (r : V → T) (w : V → V → ℤ) :
    Obstructions (Typed.Clear r w) (Typed.violation r w) where
  detect S := ((Typed.violation_spec (r := r) (w := w)).detect S).trans (Typed.oneSided_iff (r := r) (w := w))
  inside S := (Typed.violation_spec (r := r) (w := w)).inside S
  hit S hb U sub good :=
    (Typed.violation_spec (r := r) (w := w)).hit S hb U sub ((Typed.oneSided_iff (r := r) (w := w)).mpr good)

omit [Fintype V] [Enum V] [Fintype I] [Enum I] in
/-- The greedy typed witness is an obstruction map for cleanness. -/
theorem typed_obstructions (r : V → T) (a : Instance V I b) {l : List V} (full : ∀ v, v ∈ l) :
    Obstructions (Typed.Clear r a.w) (typedIn r l a) :=
  (witnessOf_card (clear_obstructions r a.w) (Typed.violation_card (r := r) (w := a.w)) full
    (Typed.clear_empty (r := r) (w := a.w)) (fun _ _ h sub => Typed.clear_mono h sub)).1

omit [Fintype V] [Enum V] [Fintype I] [Enum I] in
/-- The greedy typed witness has at most four labels. -/
theorem typed_card (r : V → T) (a : Instance V I b) {l : List V} (full : ∀ v, v ∈ l)
    (S : Finset V) : (typedIn r l a S).card ≤ 4 :=
  (witnessOf_card (clear_obstructions r a.w) (Typed.violation_card (r := r) (w := a.w)) full
    (Typed.clear_empty (r := r) (w := a.w)) (fun _ _ h sub => Typed.clear_mono h sub)).2 S

/-- The typed oracle generated from the gate constructions: the search from the
full set answers within every deletion budget, with at most four branches per
node. -/
theorem typed_recognition (r : V → T) (b : ℕ) :
    let n := Fintype.card V
    let g := gOracleCost n (typedCost n b)
    let c := typedNet V I r b
    c.ops.length ≤ g ∧ ∀ (o : Emit.Order V) (a : Instance V I b) (m : ℕ),
      let z := searchBits o c (fields a) m
      AnswerOf (Typed.Clear r a.w) m z.value ∧
        z.ticks ≤ time n g 2 (min m n) ∧ z.peak ≤ live n g (min m n) := by
  have size := typed_size (V := V) (I := I) r b
  refine ⟨size,fun o a m => ⟨?_,?_,?_⟩⟩
  · unfold searchBits
    exact search_answer_of o (typed_serves r a)
      (typed_obstructions r a (Emit.Enum.full (I := V))) m (fun U => fits_univ_min _ m U)
  · have h := traversal_bill_of o (typed_serves r a) size
      (typed_card r a (Emit.Enum.full (I := V))) (min m n₀) univ
    unfold searchBits
    rw [← start_mask]
    exact h.1
  · have h := traversal_bill_of o (typed_serves r a) size
      (typed_card r a (Emit.Enum.full (I := V))) (min m n₀) univ
    unfold searchBits
    rw [← start_mask]
    exact h.2

omit [Fintype I] [Enum V] [Enum I] [DecidableEq V] [DecidableEq T] in
/-- The answer agrees with the abstract fixed-map recognizer: it fails exactly
when that search fails, and a returned mask retains a one-sided typed core
within the deletion budget. -/
theorem typed_agrees (r : V → T) (a : Instance V I b) (m : ℕ) {z : Option (Mask V)}
    (h : AnswerOf (Typed.Clear r a.w) m z) :
    (z = none ↔ Typed.recognize r a.w m = none) ∧ ∀ u, z = some u →
      ∃ S, u = vector S ∧ Typed.OneSided r a.w S ∧ Fintype.card V ≤ S.card + m := by
  have sided (U : Finset V) : Typed.OneSided r a.w U ↔ Typed.Clear r a.w U := Typed.oneSided_iff
  cases z with
  | none =>
    refine ⟨iff_of_true rfl ((Typed.failure r a.w).mpr
      fun ⟨U,sub,size,good⟩ => h ⟨U,sub,size,(sided U).mp good⟩),fun u e => ?_⟩
    cases e
  | some u =>
    obtain ⟨S,rfl,sub,size,good⟩ := h
    refine ⟨iff_of_false (fun e => ?_) (fun e => (Typed.failure r a.w).mp e
      ⟨S,sub,size,(sided S).mpr good⟩),fun u' e => ?_⟩
    · cases e
    exact ⟨S,(Option.some.inj e).symm,(sided S).mpr good,size⟩

/-- The fixed-map typed recognizer on cells. The typed oracle of at most `g`
instructions and the depth-first search: the answer agrees with the abstract
recognizer, after at most `7n+7` cell steps per tick of its schedule, with code
linear in the depth and storage for the registers, the shared cells and one
frame per depth. -/
theorem cell_typed (r : V → T) (b : ℕ) :
    let n := Fintype.card V
    let g := gOracleCost n (typedCost n b)
    let c := typedNet V I r b
    c.ops.length ≤ g ∧ ∀ (o : Emit.Order V) (m : ℕ),
      let d := min m n
      (searchCmd o c d).size ≤ (d+1) * (2*g + 24*n + 43) + 2*n + 4 ∧
      (work (searchCmd o c d)).card ≤ g + n + 2 + (d+1)*(5*n+4) ∧
      ∀ (a : Instance V I b) (s : Store (Slot (Address V I b) V)),
        s .zero = false → (∀ i, s (.input i) = fields a i) →
      ∃ s' u, Runs (searchCmd o c d) s s' u ∧
        (answer s' = none ↔ Typed.recognize r a.w m = none) ∧
        (∀ v, answer s' = some v → ∃ S, v = vector S ∧ Typed.OneSided r a.w S ∧
          Fintype.card V ≤ S.card + m) ∧
        u ≤ (7*n+7) * time n g 2 d + n + 1 := by
  have le := typed_size (V := V) (I := I) r b
  refine ⟨le,fun o m => ⟨?_,?_,fun a s h0 hi => ?_⟩⟩
  · have := Nat.mul_le_mul_left (min m n₀ + 1)
      (show 2*(typedNet V I r b).ops.length + 24*n₀ + 43 ≤
        2*gOracleCost n₀ (typedCost n₀ b) + 24*n₀ + 43 by omega)
    have := search_code o (typedNet V I r b) (min m n₀)
    linarith
  · have := search_room o (typedNet V I r b) (min m n₀)
    linarith
  obtain ⟨s',u,run,-,ans,bd⟩ := cell_search_run o (typedNet V I r b) (fields a)
    (typedIn r (Emit.Enum.items V) a) (Typed.Clear r a.w) le (typed_serves r a)
    (typed_obstructions r a (Emit.Enum.full (I := V)))
    (typed_card r a (Emit.Enum.full (I := V))) m (fun U => fits_univ_min _ m U) s h0 hi
  exact ⟨s',u,run,(typed_agrees r a m ans).1,fun v e => (typed_agrees r a m ans).2 v e,bd⟩

end ATSPCore.Circuit
