/-
K4D10S.R1 — core-Lean (no Mathlib) prototype of R1 soundness (PROOF §P).
An R1 witness is a Q-path list `p = a … b` (j vertices) and a U-path list `w = v … u` (8 − j vertices; U-vertices and
connector vertices alike) with u ~ a and b ~ v and all 8 vertices distinct; then `p ++ w` is a closed 8-cycle.
`IsC8 adj c` : length 8, Nodup, consecutive adjacency, closing adjacency. Bridge to Mathlib `Walk.IsCycle` is the
separate (Mathlib, --setup) module; K4D11's `c2k_of_simpleCycle_2k_list` is the intended target. native, Neon review pending.
-/
namespace K4D10S

def pathB (adj : Nat → Nat → Bool) : List Nat → Bool
  | a :: b :: t => adj a b && pathB adj (b :: t)
  | _ => true

def IsC8 (adj : Nat → Nat → Bool) (c : List Nat) : Prop :=
  c.length = 8 ∧ c.Nodup ∧ pathB adj c = true ∧ ∃ x y, c.head? = some x ∧ c.getLast? = some y ∧ adj y x = true

theorem pathB_append (adj : Nat → Nat → Bool) :
    ∀ (l₁ : List Nat) (b : Nat) (l₂ : List Nat) (v : Nat),
      pathB adj (l₁ ++ [b]) = true → pathB adj (v :: l₂) = true → adj b v = true →
      pathB adj (l₁ ++ [b] ++ v :: l₂) = true
  | [], b, l₂, v, _, h2, hbv => by simp [pathB, hbv, h2]
  | [x], b, l₂, v, h1, h2, hbv => by
      simp [pathB] at h1 ⊢; exact ⟨h1, hbv, h2⟩
  | x :: y :: t, b, l₂, v, h1, h2, hbv => by
      simp only [List.cons_append, pathB, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      have := pathB_append adj (y :: t) b l₂ v (by simpa using h1.2) h2 hbv
      simpa using this

/-- R1 soundness: Q-path `qs ++ [b]` (head a), U-path `v :: ws` (last u), junctions b ~ v and u ~ a, all distinct,
total 8 vertices ⇒ an 8-cycle. -/
theorem r1_sound (adj : Nat → Nat → Bool) (a b v u : Nat) (qs ws : List Nat)
    (hp : pathB adj (qs ++ [b]) = true) (hw : pathB adj (v :: ws) = true)
    (ha : (qs ++ [b]).head? = some a) (hu : (v :: ws).getLast? = some u)
    (hbv : adj b v = true) (hua : adj u a = true)
    (hnd : (qs ++ [b] ++ v :: ws).Nodup) (hlen : (qs ++ [b] ++ v :: ws).length = 8) :
    IsC8 adj (qs ++ [b] ++ v :: ws) := by
  refine ⟨hlen, hnd, pathB_append adj qs b ws v hp hw hbv, a, u, ?_, ?_, hua⟩
  · simpa [List.head?_append] using ha
  · rw [List.getLast?_append]; simp [hu]

/-- C8-freeness of a concrete graph contradicts any R1 witness (the shape used by the checker's leaves). -/
theorem r1_contra (adj : Nat → Nat → Bool) (hfree : ∀ c, ¬ IsC8 adj c) (a b v u : Nat) (qs ws : List Nat)
    (hp : pathB adj (qs ++ [b]) = true) (hw : pathB adj (v :: ws) = true)
    (ha : (qs ++ [b]).head? = some a) (hu : (v :: ws).getLast? = some u)
    (hbv : adj b v = true) (hua : adj u a = true)
    (hnd : (qs ++ [b] ++ v :: ws).Nodup) (hlen : (qs ++ [b] ++ v :: ws).length = 8) : False :=
  hfree _ (r1_sound adj a b v u qs ws hp hw ha hu hbv hua hnd hlen)

/-- sanity on concrete data: the 8-cycle 0..7 with j = 3 split -/
def cyc8 (x y : Nat) : Bool := (y == (x + 1) % 8) || (x == (y + 1) % 8)
example : IsC8 cyc8 ([0, 1] ++ [2] ++ 3 :: [4, 5, 6, 7]) :=
  r1_sound cyc8 0 2 3 7 [0, 1] [4, 5, 6, 7] (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) rfl

end K4D10S
