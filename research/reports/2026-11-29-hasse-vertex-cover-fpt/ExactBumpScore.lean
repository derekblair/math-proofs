import Mathlib

namespace ExactBumpScore
open scoped BigOperators

/-- Digit packing is additive as an integer map, regardless of carries. -/
theorem pack_add {A : Type*} (B : ℕ) (slots : List A) (a b : A → ℕ) :
    Nat.ofDigits B (slots.map (fun x => a x+b x)) =
      Nat.ofDigits B (slots.map a) + Nat.ofDigits B (slots.map b) := by
  induction slots with
  | nil => rfl
  | cons h t ih =>
    simp only [List.map_cons, Nat.ofDigits_cons]
    rw [ih]
    ring

/-- The large additive bonus forces all available groups to contribute. -/
theorem force_all (r hits A remainder target : ℕ)
    (hhits : hits ≤ r) (hb : remainder < A)
    (hscore : hits*A+remainder = r*A+target) : hits = r := by
  by_contra hn
  have h : hits+1 ≤ r := by omega
  have hm := Nat.mul_le_mul_right A h
  rw [Nat.add_mul, one_mul] at hm
  omega

/-- In each ordered-pair digit, a vertex id and an edge's complement
meet the target exactly when the edge has the selected endpoint. -/
theorem packed_consistency {A : Type*} (slots : List A) (L : ℕ) (hL : 0 < L)
    (selected endpoint : A → ℕ)
    (hs : ∀ x ∈ slots, selected x ≤ L) (he : ∀ x ∈ slots, endpoint x ≤ L) :
    Nat.ofDigits (2*L+1) (slots.map (fun x => selected x+(L-endpoint x))) =
      Nat.ofDigits (2*L+1) (slots.map (fun _ => L)) ↔
      ∀ x ∈ slots, selected x = endpoint x := by
  constructor
  · intro hp
    have hd := Nat.ofDigits_inj_of_len_eq (b := 2*L+1) (by omega)
      (L1 := slots.map (fun x => selected x+(L-endpoint x)))
      (L2 := slots.map (fun _ => L)) (by simp)
      (by intro d hd; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
          have := hs x hx
          omega)
      (by intro d hd; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
          omega)
      hp
    intro x hx
    have hl := (List.map_inj_left.mp hd) x hx
    have := he x hx
    omega
  · intro h
    congr 1
    apply List.map_congr_left
    intro x hx
    have := h x hx
    have := he x hx
    omega

/-- One satisfiable-clause digit has exactly one admissible slack. -/
theorem unique_clause_slack (s : ℕ) (hs : s ≤ 3) :
    (∃! slack : ℕ, slack ≤ 2 ∧ s+slack = 3) ↔ 0 < s := by
  constructor
  · rintro ⟨q, hq, _⟩
    omega
  · intro h
    refine ⟨3-s, ⟨by omega, by omega⟩, ?_⟩
    intro t ht
    omega

#print axioms unique_clause_slack
#print axioms pack_add
#print axioms force_all
#print axioms packed_consistency
end ExactBumpScore
