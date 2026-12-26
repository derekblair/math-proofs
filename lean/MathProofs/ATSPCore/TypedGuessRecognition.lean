import MathProofs.ATSPCore.TypedGuessGates
import MathProofs.ATSPCore.CellSearch

/-! The recognizer of one guess, with a program. The consistency test is the
generated oracle, and the search below is the depth-first search and the cell
program of any obstruction oracle. A conflict has at most `a+1` labels, so the
charges use depth `a-1`: at most `(m+1) (a+1)^m` nodes of `g+8n+12` ticks each,
where `g` counts the gates of the oracle, and at most `7n+7` cell steps per
tick. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset Emit
open scoped Classical
open Cells

variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] {b a : ℕ}

local notation "n₀" => Fintype.card V

omit [Fintype V] [Enum V] [Fintype I] [Enum I] in
/-- The greedy consistency witness is an obstruction map for consistency with the guess. -/
theorem guess_obstructions (w : V → V → ℤ) (g : Typed.Guess V a) {l : List V} (full : ∀ v, v ∈ l) :
    Obstructions (Typed.Consistent w g) (guessIn w l g) :=
  (witnessOf_card (Typed.conflict_spec g) (Typed.conflict_card g) full
    (Typed.consistent_empty g) (fun _ _ h sub => Typed.consistent_mono sub h)).1

omit [Fintype V] [Enum V] [Fintype I] [Enum I] in
/-- The greedy consistency witness has at most `a+1` labels. -/
theorem guess_card (w : V → V → ℤ) (g : Typed.Guess V a) {l : List V} (full : ∀ v, v ∈ l)
    (S : Finset V) : (guessIn w l g S).card ≤ a + 1 :=
  (witnessOf_card (Typed.conflict_spec g) (Typed.conflict_card g) full
    (Typed.consistent_empty g) (fun _ _ h sub => Typed.consistent_mono sub h)).2 S

/-- The oracle generated from the gate constructions for one guess: the search from
the full set answers within every deletion budget, with at most `a+1` branches per
node. -/
theorem guess_recognition (g : Typed.Guess V a) (b : ℕ) :
    let n := Fintype.card V
    let h := gOracleCost n (guessCost n a b)
    let c := guessNet V I b a
    c.ops.length ≤ h ∧ ∀ (o : Emit.Order V) (A : Instance V I b) (m : ℕ),
      let z := traverse o c (guessFields A g) (min m n) (fun _ => true)
      AnswerOf (Typed.Consistent A.w g) m z.value ∧
        z.ticks ≤ time n h (a-1) (min m n) ∧ z.peak ≤ live n h (min m n) := by
  have size := guess_size (V := V) (I := I) b a
  refine ⟨size, fun o A m => ⟨?_, ?_, ?_⟩⟩
  · exact search_answer_of o (guess_serves A g)
      (guess_obstructions A.w g (Emit.Enum.full (I := V))) m (fun U => fits_univ_min _ m U)
  · have hk : ∀ S, (guessIn A.w (Emit.Enum.items V) g S).card ≤ (a-1) + 2 := fun S =>
      (guess_card A.w g (Emit.Enum.full (I := V)) S).trans (by omega)
    have h := traversal_bill_of o (guess_serves A g) size hk (min m n₀) univ
    rw [← start_mask]
    exact h.1
  · have hk : ∀ S, (guessIn A.w (Emit.Enum.items V) g S).card ≤ (a-1) + 2 := fun S =>
      (guess_card A.w g (Emit.Enum.full (I := V)) S).trans (by omega)
    have h := traversal_bill_of o (guess_serves A g) size hk (min m n₀) univ
    rw [← start_mask]
    exact h.2

omit [Enum V] [Fintype I] [Enum I] [DecidableEq V] in
/-- The answer for one guess agrees with the abstract conflict search of that
guess: it fails exactly when that search fails, and a returned mask retains a
typed core within the deletion budget. -/
theorem guess_agrees (w : V → V → ℤ) (g : Typed.Guess V a) (m : ℕ) {z : Option (Mask V)}
    (h : AnswerOf (Typed.Consistent w g) m z) :
    (z = none ↔ ATSPCore.search (Typed.conflict w g) m univ = none) ∧
    ∀ u, z = some u → ∃ S, u = vector S ∧ Typed.Core w a S ∧ Fintype.card V ≤ S.card + m := by
  have spec := Typed.conflict_spec (w := w) g
  cases z with
  | none =>
    exact ⟨⟨fun _ => (ATSPCore.rejected spec).mpr h, fun _ => rfl⟩, fun u e => by cases e⟩
  | some u =>
    obtain ⟨S, rfl, sub, size, good⟩ := h
    refine ⟨⟨?_, fun e => absurd ⟨S, sub, size, good⟩ ((ATSPCore.rejected spec).mp e)⟩, fun u' e => ?_⟩
    · intro e
      cases e
    · cases e
      exact ⟨S, rfl, Typed.core_of_consistent good, size⟩

/-- One guess on cells. The oracle of at most `h` instructions and the depth-first search:
the answer agrees with the abstract conflict search of the guess, after at most `7n+7` cell
steps per tick of its schedule, with code linear in the depth and storage for the registers,
the shared cells and one frame per depth. -/
theorem cell_guess (b a : ℕ) :
    let n := Fintype.card V
    let h := gOracleCost n (guessCost n a b)
    let c := guessNet V I b a
    c.ops.length ≤ h ∧ ∀ (o : Emit.Order V) (m : ℕ),
      let d := min m n
      (searchCmd o c d).size ≤ (d+1) * (2*h + 24*n + 43) + 2*n + 4 ∧
      (work (searchCmd o c d)).card ≤ h + n + 2 + (d+1)*(5*n+4) ∧
      ∀ (A : Instance V I b) (g : Typed.Guess V a)
        (s : Store (Slot (Address V I b ⊕ GuessSlot V a) V)),
        s .zero = false → (∀ i, s (.input i) = guessFields A g i) →
      ∃ s' u, Runs (searchCmd o c d) s s' u ∧
        (answer s' = none ↔ ATSPCore.search (Typed.conflict A.w g) m univ = none) ∧
        (∀ v, answer s' = some v → ∃ S, v = vector S ∧ Typed.Core A.w a S ∧
          Fintype.card V ≤ S.card + m) ∧
        u ≤ (7*n+7) * time n h (a-1) d + n + 1 := by
  have le := guess_size (V := V) (I := I) b a
  refine ⟨le, fun o m => ⟨?_, ?_, fun A g s h0 hi => ?_⟩⟩
  · have := Nat.mul_le_mul_left (min m n₀ + 1)
      (show 2*(guessNet V I b a).ops.length + 24*n₀ + 43 ≤
        2*gOracleCost n₀ (guessCost n₀ a b) + 24*n₀ + 43 by omega)
    have := search_code o (guessNet V I b a) (min m n₀)
    linarith
  · have := search_room o (guessNet V I b a) (min m n₀)
    linarith
  obtain ⟨s', u, run, e, ans, bd⟩ := cell_search_run o (guessNet V I b a) (guessFields A g)
    (guessIn A.w (Emit.Enum.items V) g) (Typed.Consistent A.w g)
    (g := gOracleCost n₀ (guessCost n₀ a b)) (L := a - 1) le (guess_serves A g)
    (guess_obstructions A.w g (Emit.Enum.full (I := V)))
    (fun S => (guess_card A.w g (Emit.Enum.full (I := V)) S).trans (by omega)) m
    (fun U => fits_univ_min _ m U) s h0 hi
  exact ⟨s', u, run, (guess_agrees A.w g m ans).1, fun v e' => (guess_agrees A.w g m ans).2 v e', bd⟩

end ATSPCore.Circuit
