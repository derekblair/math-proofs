/-
  `HairyK5.lean`: Formal sharpness witness for `Δ = 5, C6Free` (`ω_S(hairyK5) = 15`).
  Vertices `{0, 2, 3, 4, 5}` form a `K_5`, with pendant leaves `1 ~ 0`, `6 ~ 2`, `7 ~ 3`,
  `8 ~ 4`, `9 ~ 5` (`n = 10`, `15` edges, all `15` in the strong clique `C`).
-/

import ReductionC6

namespace Erdos149

open SimpleGraph

def hairyK5Adj (u v : Fin 10) : Bool :=
  let a := u.1
  let b := v.1
  let inCore (x : ℕ) : Bool := x == 0 || x == 2 || x == 3 || x == 4 || x == 5
  if a == b then false
  else if inCore a && inCore b then true
  else (a == 0 && b == 1) || (a == 1 && b == 0) ||
       (a == 2 && b == 6) || (a == 6 && b == 2) ||
       (a == 3 && b == 7) || (a == 7 && b == 3) ||
       (a == 4 && b == 8) || (a == 8 && b == 4) ||
       (a == 5 && b == 9) || (a == 9 && b == 5)

lemma hairyK5Adj_symm (u v : Fin 10) : hairyK5Adj u v = hairyK5Adj v u := by
  revert u v
  decide

lemma hairyK5Adj_irrefl (u : Fin 10) : hairyK5Adj u u = false := by
  revert u
  decide

def hairyK5 : SimpleGraph (Fin 10) where
  Adj u v := hairyK5Adj u v = true
  symm := ⟨fun u v h => by rwa [hairyK5Adj_symm]⟩
  loopless := ⟨fun u h => by rw [hairyK5Adj_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel hairyK5.Adj := fun u v =>
  inferInstanceAs (Decidable (hairyK5Adj u v = true))

private def hairyK5EdgePairs : List (Fin 10 × Fin 10) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5),
   (0, 1), (2, 6), (3, 7), (4, 8), (5, 9)]

def hairyK5Edges : Finset (Sym2 (Fin 10)) :=
  (hairyK5EdgePairs.map fun (a, b) => s(a, b)).toFinset

theorem hairyK5Edges_card : hairyK5Edges.card = 15 := by
  decide

theorem hairyK5_maxDegree : hairyK5.maxDegree ≤ 5 := by
  refine hairyK5.maxDegree_le_of_forall_degree_le 5 ?_
  decide

theorem hairyK5_strongClique : STRC6.IsStrongCliqueMathlib hairyK5 hairyK5Edges 15 := by
  rw [← STRC6.isStrongClique_iff_mathlib]
  refine ⟨by rw [hairyK5Edges_card], ?_, ?_⟩
  · have hbool : hairyK5EdgePairs.all (fun p => hairyK5Adj p.1 p.2) = true := by decide
    intro e he
    have he' : e ∈ hairyK5Edges := Finset.mem_def.mpr he
    rw [hairyK5Edges, List.mem_toFinset, List.mem_map] at he'
    rcases he' with ⟨p, hp, rfl⟩
    have hadj := List.all_eq_true.mp hbool p hp
    exact ⟨p.1, p.2, rfl, hadj⟩
  · have hstr : hairyK5EdgePairs.all (fun p₁ => hairyK5EdgePairs.all fun p₂ =>
        p₁.1 == p₂.1 || p₁.1 == p₂.2 || p₁.2 == p₂.1 || p₁.2 == p₂.2 ||
        hairyK5Adj p₁.1 p₂.1 || hairyK5Adj p₁.1 p₂.2 ||
        hairyK5Adj p₁.2 p₂.1 || hairyK5Adj p₁.2 p₂.2) = true := by
      decide
    intro e₁ he₁ e₂ he₂
    have he₁' : e₁ ∈ hairyK5Edges := Finset.mem_def.mpr he₁
    have he₂' : e₂ ∈ hairyK5Edges := Finset.mem_def.mpr he₂
    rw [hairyK5Edges, List.mem_toFinset, List.mem_map] at he₁' he₂'
    rcases he₁' with ⟨p₁, hp₁, rfl⟩
    rcases he₂' with ⟨p₂, hp₂, rfl⟩
    have hb := List.all_eq_true.mp (List.all_eq_true.mp hstr p₁ hp₁) p₂ hp₂
    simp only [Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact ⟨p₁.1, p₂.1, by simp, by simp, Or.inl h⟩
    · exact ⟨p₁.1, p₂.2, by simp, by simp, Or.inl h⟩
    · exact ⟨p₁.2, p₂.1, by simp, by simp, Or.inl h⟩
    · exact ⟨p₁.2, p₂.2, by simp, by simp, Or.inl h⟩
    · exact ⟨p₁.1, p₂.1, by simp, by simp, Or.inr h⟩
    · exact ⟨p₁.1, p₂.2, by simp, by simp, Or.inr h⟩
    · exact ⟨p₁.2, p₂.1, by simp, by simp, Or.inr h⟩
    · exact ⟨p₁.2, p₂.2, by simp, by simp, Or.inr h⟩

/-- Every vertex on a simple cycle of length ≥ 3 has at least two distinct neighbors, hence
    must belong to the 5-vertex `K_5` core `{0, 2, 3, 4, 5}`, ruling out any `C_6`. -/
theorem hairyK5_c6Free :
    ¬ ∃ (u : Fin 10) (p : hairyK5.Walk u u), p.IsCycle ∧ p.length = 6 := by
  rw [← c6Free_iff_no_walk_isCycle]
  rintro ⟨_, f, hf_inj, hf_adj⟩
  have htwo : ∀ a b c : Fin 10, hairyK5.Adj a b → hairyK5.Adj a c → b ≠ c →
      a.1 = 0 ∨ a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5 := by
    decide
  let to5 : Fin 6 → Fin 5 := fun i =>
    let v := (f i).1
    if v = 0 then 0
    else if v = 2 then 1
    else if v = 3 then 2
    else if v = 4 then 3
    else 4
  have hcore : ∀ i : Fin 6, (f i).1 = 0 ∨ (f i).1 = 2 ∨ (f i).1 = 3 ∨ (f i).1 = 4 ∨ (f i).1 = 5 := by
    intro i
    let prev : Fin 6 := ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
    let next : Fin 6 := ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩
    have hprev_next : prev ≠ next := by
      intro h
      have hv := congrArg Fin.val h
      rcases i with ⟨i, hi⟩
      dsimp [prev, next] at hv
      omega
    have h1 : hairyK5.Adj (f prev) (f i) := by
      have hidx : (⟨(prev.1 + 1) % 6, Nat.mod_lt _ (Fin.pos prev)⟩ : Fin 6) = i := by
        apply Fin.ext
        rcases i with ⟨i, hi⟩
        dsimp [prev]
        omega
      exact hidx ▸ hf_adj prev
    have h2 : hairyK5.Adj (f i) (f next) := hf_adj i
    exact htwo (f i) (f prev) (f next) h1.symm h2 (fun h => hprev_next (hf_inj h))
  have hto5_inj : Function.Injective to5 := by
    intro i j hij
    apply hf_inj
    apply Fin.ext
    rcases hcore i with hi | hi | hi | hi | hi <;>
    rcases hcore j with hj | hj | hj | hj | hj <;>
    simp only [to5, hi, hj] at hij <;>
    first | omega | (exfalso; revert hij; decide)
  have hcard := Fintype.card_le_of_injective to5 hto5_inj
  simp at hcard

#print axioms hairyK5Edges_card
#print axioms hairyK5_maxDegree
#print axioms hairyK5_strongClique
#print axioms hairyK5_c6Free

end Erdos149
