import MathProofs.Erdos151.RamseyFloorWitness

/-! Propagation of the three cap-six floors. The floor hypotheses can also
be supplied by the four rooted exclusions in RamseyFloorWitness. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

namespace FloorCascade

structure Line where
  order : ℕ
  edges : ℕ
  slope : ℕ
  intercept : ℕ

def bound (k : ℕ) (rows : List Line) (n : ℕ) : ℕ :=
  match rows.find? (fun r => decide (r.order = n)) with
  | some r => r.edges
  | none => edgeFloor k n

def checks (k : ℕ) (f : ℕ → ℕ) (r : Line) : Bool :=
  decide ((r.order - r.slope) * (2 * (r.edges - 1)) < r.order * r.intercept) &&
    (List.range (k + 2)).all fun d =>
      let q := r.order - (d + 1)
      decide (cutoff k ≤ q ∨ r.slope * d + r.intercept ≤ 2 * f q + 2 * (d * d))

theorem lift {W : Type} [Fintype W] {A : SimpleGraph W} {T : Finset W}
    {k : ℕ} (h : Thin A T (k + 1)) (hi : k + 1 ≤ 9)
    {f : ℕ → ℕ} (floor : ∀ v ∈ T, 2 * f (dual A T v).card ≤ mass A (dual A T v))
    {rows : List Line} (ok : rows.all (checks k f) = true) :
    2 * bound (k + 1) rows T.card ≤ mass A T := by
  unfold bound
  split
  next r found =>
    have mem := List.mem_of_find?_eq_some found
    have hit : decide (r.order = T.card) = true := List.find?_some (p := fun x : Line => decide (x.order = T.card)) found
    have size := of_decide_eq_true hit
    have ck := List.all_eq_true.mp ok r mem
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ck
    exact h.raise_floor size.symm f floor r.slope r.intercept (by omega) ck.1
      (fun d up allowed => (ck.2 d (by omega)).resolve_left (Nat.not_le.mpr allowed))
  next => exact (edge_bounds (k + 1) hi h).2

def six (n : ℕ) : ℕ :=
  if n = 19 then 37 else if n = 20 then 44 else if n = 21 then 51 else edgeFloor 6 n

def seven : List Line :=
  [⟨25,62,3,108⟩, ⟨26,71,6,108⟩, ⟨27,80,8,112⟩, ⟨28,90,12,102⟩, ⟨29,99,14,102⟩]

def eight : List Line :=
  [⟨31,90,6,144⟩, ⟨32,99,4,172⟩, ⟨33,110,7,172⟩, ⟨34,121,8,184⟩,
   ⟨35,133,12,174⟩, ⟨36,144,9,215⟩]

def nine : List Line :=
  [⟨38,129,6,216⟩, ⟨39,140,8,222⟩, ⟨40,152,11,219⟩, ⟨41,163,7,269⟩,
   ⟨42,177,11,260⟩, ⟨43,191,12,274⟩]

variable (floors : SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51)
variable {W : Type} [Fintype W] {A : SimpleGraph W} {T : Finset W}
include floors

theorem atSix (h : Thin A T 6) : 2 * six T.card ≤ mass A T := by
  unfold six
  split_ifs with a b c
  · exact floors.1 h a
  · exact floors.2.1 h b
  · exact floors.2.2 h c
  exact (edge_bounds 6 (by decide) h).2

theorem atSeven (h : Thin A T 7) : 2 * bound 7 seven T.card ≤ mass A T :=
  lift (k := 6) h (by decide) (fun _ u => atSix floors (h.away u)) (by decide +kernel)

theorem atEight (h : Thin A T 8) : 2 * bound 8 eight T.card ≤ mass A T :=
  lift (k := 7) h (by decide) (fun _ u => atSeven floors (h.away u)) (by decide +kernel)

theorem atNine (h : Thin A T 9) : 2 * bound 9 nine T.card ≤ mass A T :=
  lift (k := 8) h (by decide) (fun _ u => atEight floors (h.away u)) (by decide +kernel)

end FloorCascade
end Erdos151
