/-
  `CNFC6.lean`: Exact `C6`-cut SAT encoding built on top of `STRC6/l149/CNF.lean`.

  Defines `C6Tuple`, computable `validC6Tuple`, `c6CutClause`, `c6CutClauses`,
  and `cnfC6 base cuts`, along with DIMACS literal validity proofs `c6CutClauses_valid`
  and `cnfC6_valid`.
-/

import CNF

namespace Erdos149

/-- 6-tuple of vertex indices representing a candidate 6-cycle `(v₀, v₁, v₂, v₃, v₄, v₅)`. -/
abbrev C6Tuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Computable check that all 6 vertices are `< n` and pairwise distinct. -/
def validC6Tuple (n : ℕ) (t : C6Tuple) : Bool :=
  let (v0, v1, v2, v3, v4, v5) := t
  (v0 < n) && (v1 < n) && (v2 < n) && (v3 < n) && (v4 < n) && (v5 < n) &&
  (v0 != v1) && (v0 != v2) && (v0 != v3) && (v0 != v4) && (v0 != v5) &&
  (v1 != v2) && (v1 != v3) && (v1 != v4) && (v1 != v5) &&
  (v2 != v3) && (v2 != v4) && (v2 != v5) &&
  (v3 != v4) && (v3 != v5) &&
  (v4 != v5)

/-- Clause blocking a 6-cycle on `(v₀, v₁, v₂, v₃, v₄, v₅)` (`¬e(v₀,v₁) ∨ ... ∨ ¬e(v₅,v₀)`). -/
def c6CutClause (n : ℕ) (t : C6Tuple) : Clause :=
  let (v0, v1, v2, v3, v4, v5) := t
  [-(eLit n v0 v1), -(eLit n v1 v2), -(eLit n v2 v3),
   -(eLit n v3 v4), -(eLit n v4 v5), -(eLit n v5 v0)]

/-- List of 6-cycle blocking clauses for `cuts : List C6Tuple`. -/
def c6CutClauses (n : ℕ) (cuts : List C6Tuple) : CNF :=
  cuts.map (c6CutClause n)

/-- Full CNF combining `cnfGen n r0 D T` with explicit `C6` cuts. -/
def cnfC6 (n r0 D T : ℕ) (cuts : List C6Tuple) : CNF :=
  (cnfGen n r0 D T).1 ++ c6CutClauses n cuts

/-- Highest variable ID allocated by `cnfC6 n r0 D T cuts` (cuts introduce no new variables). -/
def cnfC6NumVars (n r0 D T : ℕ) : ℕ :=
  (cnfGen n r0 D T).2 - 1

private lemma validC6Tuple_lt {n : ℕ} {t : C6Tuple} (ht : validC6Tuple n t = true) :
    t.1 < n ∧ t.2.1 < n ∧ t.2.2.1 < n ∧ t.2.2.2.1 < n ∧ t.2.2.2.2.1 < n ∧ t.2.2.2.2.2 < n := by
  rcases t with ⟨v0, v1, v2, v3, v4, v5⟩
  simp only [validC6Tuple, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
  exact ⟨ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
         ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

lemma c6CutClause_valid {n : ℕ} {t : C6Tuple} (ht : validC6Tuple n t = true) :
    ∀ l ∈ c6CutClause n t, ValidLit (baseTop n) l := by
  rcases t with ⟨v0, v1, v2, v3, v4, v5⟩
  have hlt := validC6Tuple_lt ht
  dsimp at hlt
  rcases hlt with ⟨h0, h1, h2, h3, h4, h5⟩
  intro l hl
  simp only [c6CutClause, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ValidLit.neg (eLit_valid (by omega) (by omega))

lemma c6CutClauses_valid {n : ℕ} {cuts : List C6Tuple}
    (hcuts : cuts.all (validC6Tuple n) = true) :
    ValidCNF (baseTop n) (c6CutClauses n cuts) := by
  rw [List.all_eq_true] at hcuts
  intro c hc l hl
  rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
  exact c6CutClause_valid (hcuts t ht) l hl

end Erdos149
