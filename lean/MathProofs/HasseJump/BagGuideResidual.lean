import MathProofs.HasseJump.Basic

/-! # Unit residual arcs and the first crossing

Keep parallel copies of an arc as separate list entries. A scan removes
one crossing copy, retaining the others in order. The second projection
counts the entries inspected, including the last one when the scan hits.
-/

namespace HasseJump.Frontier.Detour.Guide.Flow
open Finset

variable {V : Type} [DecidableEq V]

def cap (S : Finset V) : List (V × V) → ℕ
  | [] => 0
  | (x,y) :: es => (if x ∈ S ∧ y ∉ S then 1 else 0) + cap S es

theorem cap_append (S : Finset V) (a b : List (V × V)) :
    cap S (a ++ b) = cap S a + cap S b := by
  induction a with
  | nil => simp [cap]
  | cons e a ih => rcases e with ⟨x,y⟩; simp [cap, ih, Nat.add_assoc]

def scan (S : Finset V) : List (V × V) → Option (V × V × List (V × V)) × ℕ
  | [] => (none, 0)
  | (x,y) :: es =>
    if x ∈ S ∧ y ∉ S then (some (x,y,es), 1)
    else
      let (hit, k) := scan S es
      (hit.map (fun (a,b,r) => (a,b,(x,y)::r)), k+1)

/-- Removing a single copy accounts for its contribution on *every* shore. -/
def Found (S : Finset V) (es : List (V × V)) :
    Option (V × V × List (V × V)) → Prop
  | none => cap S es = 0
  | some (x,y,r) => x ∈ S ∧ y ∉ S ∧ es.length = r.length + 1 ∧
      ∀ T : Finset V, cap T es = cap T ((x,y)::r)

theorem scan_spec (S : Finset V) (es : List (V × V)) :
    Found S es (scan S es).1 ∧ (scan S es).2 ≤ es.length := by
  induction es with
  | nil => simp [scan, Found, cap]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    by_cases cross : x ∈ S ∧ y ∉ S
    · simp [scan, cross, Found]
    rw [scan, ite_eq_right cross]
    obtain ⟨h, k⟩ := ih
    cases eq : scan S es with
    | mk hit i =>
      rw [eq] at h k
      cases hit with
      | none =>
        change cap S es = 0 at h
        simp only [Option.map_none, Found, cap, ite_eq_right cross, h, Nat.zero_add, List.length_cons]
        exact ⟨trivial, Nat.add_le_add_right k _⟩
      | some z =>
        rcases z with ⟨a,b,r⟩
        obtain ⟨ha, hb, len, all⟩ := h
        refine ⟨⟨ha, hb, by simp [len], fun T => ?_⟩, Nat.add_le_add_right k 1⟩
        rw [cap, all T, cap, cap, cap, Nat.add_left_comm]

end HasseJump.Frontier.Detour.Guide.Flow
