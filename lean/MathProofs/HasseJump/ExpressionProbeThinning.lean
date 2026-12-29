import MathProofs.HasseJump.ExpressionProbeRankSubmodular

/-! # Thinning the vector pool without weakening a lower bound

A required owner may retain both vectors. At every optional owner
one of the two deletions preserves all the rank inequalities at once.
If both failed, uncross their two witnesses after the deletions.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {G : V → V → Prop} [DecidableRel G]
  {W U : Finset V} {r : ℕ} {E : Finset (V × Bool)}

def Enough (G : V → V → Prop) [DecidableRel G] (W U : Finset V) (r : ℕ)
    (E : Finset (V × Bool)) :=
  ∀ A, W ⊆ A → A ⊆ U → A.card + r ≤ poolRank G (E ∩ owners A)

omit [Fintype V] in
private theorem failure (h : Enough G W U r E) (x : V × Bool)
    (bad : ¬ Enough G W U r (E.erase x)) :
    ∃ A, W ⊆ A ∧ A ⊆ U ∧ x.1 ∈ A ∧
      poolRank G (E.erase x ∩ owners A) < A.card + r := by
  unfold Enough at bad
  push Not at bad
  obtain ⟨A,wa,au,lt⟩ := bad
  refine ⟨A,wa,au,?_,lt⟩
  by_contra miss
  have eq : E.erase x ∩ owners A = E ∩ owners A := by
    ext y
    by_cases e : y = x
    · simp [e,owners,miss]
    · simp [e]
  rw [eq] at lt
  exact lt.not_ge (h A wa au)

theorem Enough.erase_pair (h : Enough G W U r E) {v : V} (free : v ∉ W) :
    Enough G W U r (E.erase (v,false)) ∨ Enough G W U r (E.erase (v,true)) := by
  by_contra neither
  obtain ⟨A,wa,au,va,left⟩ := failure h (v,false) (fun p => neither (.inl p))
  obtain ⟨B,wb,bu,vb,right⟩ := failure h (v,true) (fun p => neither (.inr p))
  change v ∈ A at va
  change v ∈ B at vb
  let L := E.erase (v,false) ∩ owners A
  let R := E.erase (v,true) ∩ owners B
  have meet : L ∩ R = E ∩ owners ((A ∩ B).erase v) := by
    ext ⟨x,b⟩
    by_cases e : x = v
    · subst x
      cases b <;> simp [L,R,owners]
    · simp [L,R,owners,e] <;> tauto
  have join : L ∪ R = E ∩ owners (A ∪ B) := by
    ext ⟨x,b⟩
    by_cases e : x = v
    · subst x
      cases b <;> simp [L,R,owners,va,vb]
    · simp only [L,R,owners,mem_union,mem_inter,mem_erase,mem_product,
        Prod.mk.injEq,e,false_and,mem_univ,true_and,and_true,not_false_eq_true]
      tauto
  have keep : W ⊆ (A ∩ B).erase v := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => free (e ▸ hx),mem_inter.mpr ⟨wa hx,wb hx⟩⟩
  have low := h _ keep ((erase_subset _ _).trans (inter_subset_left.trans au))
  have high := h _ (wa.trans subset_union_left) (union_subset au bu)
  have bound := pool_submodular G L R
  rw [meet,join] at bound
  have total := card_union_add_card_inter A B
  have drop := card_erase_add_one (show v ∈ A ∩ B from mem_inter.mpr ⟨va,vb⟩)
  change poolRank G L < A.card + r at left
  change poolRank G R < B.card + r at right
  omega

end HasseJump.Clique.Search.Probe
