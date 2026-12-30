import MathProofs.DyadicRank.SegmentBounds

/-! Pair programs need only three literal values. Their reservation
also has room for a stop record immediately after the last gate. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Formula
variable {I V : Type}

def Simple : Gate I → Prop
  | .const z => z = 0 ∨ z = 1 ∨ z = -1
  | .add _ _ | .mul _ _ => True

def SimpleCode (ps : Code I) : Prop := ∀ t ∈ ps, Simple t.2

theorem SimpleCode.append {ps qs : Code I} (hp : SimpleCode ps) (hq : SimpleCode qs) :
    SimpleCode (ps ++ qs) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hp t) (hq t)

theorem SimpleCode.single (j : I) (g : Gate I) (h : Simple g) :
    SimpleCode [(j,g)] := by
  intro t ht
  rw [List.mem_singleton.mp ht]
  exact h

def SimpleFormula : Formula I → Prop
  | .lit z => Simple (I := I) (.const z)
  | .leaf _ => True
  | .node _ a b => SimpleFormula a ∧ SimpleFormula b

theorem simple_emit (k : ℕ) (f : Formula I) (s : ℕ) (h : SimpleFormula f) :
    SimpleCode (emit k f s) := by
  induction f generalizing s with
  | lit z =>
    rw [emit]
    exact SimpleCode.single (slot I k s) (.const z) h
  | leaf i =>
    intro t ht
    rw [emit] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Or.inr (Or.inl rfl)
    · rw [List.mem_singleton.mp ht]
      exact True.intro
  | node m a b ha hb =>
    rw [SimpleFormula] at h
    rw [emit]
    refine (ha s h.1).append ((hb (s+1) h.2).append (SimpleCode.single _ _ ?_))
    cases m <;> exact True.intro

theorem simple_gather (s : Finset V) (f : V → Formula I) (h : ∀ v, SimpleFormula (f v)) :
    SimpleFormula (gather s f) := by
  suffices ∀ js, SimpleFormula (collect f js) from this s.toList
  intro js
  induction js with
  | nil => exact Or.inl rfl
  | cons j js ih => exact ⟨ih,h j⟩

theorem simple_inject (s : Finset V) (p : ℕ) (w : Fin p → V → Formula I)
    (h : ∀ j a, SimpleFormula (w j a)) : SimpleFormula (inject s p w) := by
  induction p with
  | zero => exact Or.inr (Or.inl rfl)
  | succ p ih =>
    have hm (i : Fin p) : SimpleFormula (inject s p (combine w i)) := by
      apply ih
      intro j a
      unfold combine
      split
      · exact ⟨h 0 a,h j.succ a⟩
      · exact h j.succ a
    rw [inject]
    exact ⟨⟨simple_gather s (w 0) (h 0),ih (fun j => w j.succ) (fun j => h _)⟩,
      simple_gather Finset.univ (fun i => inject s p (combine w i)) hm,Or.inr (Or.inr rfl)⟩

end DyadicRank.Tape.Ram

namespace DyadicRank.Sieve.Pinned
open Tape.Formula Tape.Ram
variable {n : ℕ}

theorem pair_simple (N : Fin n → List (Fin n)) (p : ℕ) (t : Fin n × Fin n) :
    SimpleFormula (pairFormula N p t) := by
  exact ⟨⟨True.intro,True.intro⟩,
    simple_inject (allowed N t.1 t.2) p (middleInputs n p) (fun _ _ => True.intro)⟩

theorem segment_alphabet (N : Fin n → List (Fin n)) (p : ℕ) (t : Fin n × Fin n) :
    SimpleCode (emit (3*p+1) (pairFormula N p t) 0) :=
  simple_emit _ _ _ (pair_simple N p t)

theorem segment_room (N : Fin n → List (Fin n)) (p : ℕ) (t : Fin n × Fin n) :
    (pairFormula N p t).size < depthLimit n p := by
  have hl := size_inject (allowed N t.1 t.2) p 2 (middleInputs n p) (fun _ _ => le_rfl)
  have hs : (allowed N t.1 t.2).card ≤ n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (allowed N t.1 t.2)
  have hd := hl.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hs))
  rw [Nat.succ_eq_add_one] at hd
  simp only [pairFormula,size,depthLimit,coefficient,Nat.mul_add]
  omega

end DyadicRank.Sieve.Pinned
