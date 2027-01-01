import MathProofs.HasseJump.BagGuideResidual

/-! # A residual search with a stack of discovery arcs

If the sink is reached, unwind the discovery arcs. The pending path starts
at a reached vertex. When that vertex is the new head, reverse its discovery
arc and move the start to the tail. Otherwise restore the arc unchanged.
On failure the reached set itself certifies a zero residual cut.

Charge one unit for each arc inspected by a scan and one for each discovery
unwound. This does not price the implementation of finite-set operations.
-/

namespace HasseJump.Frontier.Detour.Guide.Flow
open Finset

variable {V : Type} [DecidableEq V]

abbrev Step (V : Type) := Finset V ⊕ (V × List (V × V))

def restore (x y : V) : Step V → Step V
  | .inl S => .inl S
  | .inr (a,r) =>
    if a = y then .inr (x,(y,x)::r) else .inr (a,(x,y)::r)

def walk (d : V) : ℕ → Finset V → List (V × V) → Step V × ℕ
  | 0, S, es => (if d ∈ S then .inr (d,es) else .inl S, 0)
  | k+1, S, es =>
    if d ∈ S then (.inr (d,es), 0)
    else
      match scan S es with
      | (none, i) => (.inl S, i)
      | (some (x,y,r), i) =>
        let (h, j) := walk d k (insert y S) r
        (restore x y h, i+1+j)

/-- The potential change telescopes even for a shore crossed in both directions. -/
def Valid (d : V) (S : Finset V) (es : List (V × V)) : Step V → Prop
  | .inl T => S ⊆ T ∧ d ∉ T ∧ cap T es = 0
  | .inr (a,r) => a ∈ S ∧ r.length = es.length ∧
      ∀ T : Finset V, cap T es + (if d ∈ T then 1 else 0) =
        cap T r + (if a ∈ T then 1 else 0)

theorem restore_valid {d x y : V} {S : Finset V} {es r : List (V × V)} {h : Step V}
    (hit : Found S es (some (x,y,r))) (ok : Valid d (insert y S) r h) :
    Valid d S es (restore x y h) := by
  obtain ⟨hx, _, len, all⟩ := hit
  cases h with
  | inl T =>
    obtain ⟨sub, out, zero⟩ := ok
    have hy := sub (mem_insert_self y S)
    refine ⟨(subset_insert _ _).trans sub, out, ?_⟩
    rw [all T]
    simp [cap, hy, zero]
  | inr p =>
    rcases p with ⟨a,l⟩
    obtain ⟨ha, size, potential⟩ := ok
    rw [restore]
    split
    · next eq =>
        subst a
        refine ⟨hx, by rw [List.length_cons, size, len], fun T => ?_⟩
        rw [all T, cap, cap]
        specialize potential T
        by_cases u : x ∈ T <;> by_cases v : y ∈ T <;>
          simp only [u, v, not_true_eq_false, not_false_eq_true, and_true, and_false,
            ite_true, ite_false] at potential ⊢ <;> omega
    · next ne =>
        refine ⟨(mem_insert.mp ha).resolve_left ne, by rw [List.length_cons, size, len], fun T => ?_⟩
        rw [all T, cap, cap, Nat.add_assoc, potential T, Nat.add_assoc]

theorem walk_spec [Fintype V] (d : V) (k : ℕ) (S : Finset V) (es : List (V × V))
    (fuel : Fintype.card V ≤ S.card + k) :
    Valid d S es (walk d k S es).1 ∧ (walk d k S es).2 ≤ k * (es.length + 1) := by
  induction k generalizing S es with
  | zero =>
    have eq := eq_of_subset_of_card_le (subset_univ S) (by simpa using fuel)
    have h : d ∈ S := eq.symm ▸ mem_univ d
    simp [walk, h, Valid]
  | succ k ih =>
    by_cases h : d ∈ S
    · simp [walk, h, Valid]
    rw [walk, ite_eq_right h, Nat.succ_mul]
    have spec := scan_spec S es
    cases e : scan S es with
    | mk hit i =>
      rw [e] at spec
      obtain ⟨hitOK, cost⟩ := spec
      change i ≤ es.length at cost
      cases hit with
      | none =>
        exact ⟨⟨Subset.rfl, h, hitOK⟩, by dsimp; omega⟩
      | some p =>
        rcases p with ⟨x,y,r⟩
        change Found S es (some (x,y,r)) at hitOK
        have hy := hitOK.2.1
        have len := hitOK.2.2.1
        have recOK := ih (insert y S) r (by rw [card_insert_of_notMem hy]; omega)
        have low : (walk d k (insert y S) r).2 ≤ k * (es.length+1) :=
          recOK.2.trans (Nat.mul_le_mul_left _ (by omega))
        exact ⟨restore_valid hitOK recOK.1, by dsimp; omega⟩

end HasseJump.Frontier.Detour.Guide.Flow
