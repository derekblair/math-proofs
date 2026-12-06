import Mathlib
set_option maxHeartbeats 0
namespace C8Deg6Witness
def a (v : Fin 13) : Prop := v.val < 3
def w (v : Fin 13) : Prop := 3 ≤ v.val ∧ v.val < 5
def x (v : Fin 13) : Prop := 5 ≤ v.val ∧ v.val < 9
def leaf (u v : Fin 13) : Prop :=
  (u.val = 3 ∧ (v.val = 9 ∨ v.val = 10)) ∨
  (u.val = 4 ∧ (v.val = 11 ∨ v.val = 12))
instance (v) : Decidable (a v) := inferInstanceAs (Decidable (v.val < 3))
instance (v) : Decidable (w v) := inferInstanceAs (Decidable (3 ≤ v.val ∧ v.val < 5))
instance (v) : Decidable (x v) := inferInstanceAs (Decidable (5 ≤ v.val ∧ v.val < 9))
instance (u v) : Decidable (leaf u v) := by unfold leaf; infer_instance
def R (u v : Fin 13) : Prop :=
  (a u ∧ (w v ∨ x v)) ∨ (a v ∧ (w u ∨ x u)) ∨
  (w u ∧ w v ∧ u ≠ v) ∨ leaf u v ∨ leaf v u
instance (u v) : Decidable (R u v) := by unfold R; infer_instance
def G : SimpleGraph (Fin 13) where
  Adj := R
  symm := ⟨by intro u v h; unfold R at *; tauto⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩
instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (R _ _))
theorem cap : ∀ v, G.degree v ≤ 6 := by decide +kernel
theorem exact_at : G.degree (0 : Fin 13) = 6 := by decide +kernel
theorem card : G.edgeFinset.card = 23 := by decide +kernel
theorem strong_edges : ∀ a b c d : Fin 13, G.Adj a b → G.Adj c d →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by decide +kernel

theorem leaf_unique_neighbor :
    ∀ u v t : Fin 13, 9 ≤ u.val → G.Adj u v → G.Adj u t → v = t := by decide +kernel

theorem extra_pair :
    ∀ u v : Fin 13, u.val < 9 → v.val < 9 → ¬a u → ¬a v → G.Adj u v →
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by decide +kernel


open Finset

private theorem adj_next : ∀ i : Fin 8, (SimpleGraph.cycleGraph 8).Adj i (i+1) := by decide
private theorem adj_prev : ∀ i : Fin 8, (SimpleGraph.cycleGraph 8).Adj i (i-1) := by decide
private theorem ne_prev_next : ∀ i : Fin 8, i+1 ≠ i-1 := by decide

def marks (b : Fin 8 → Bool) := (univ : Finset (Fin 8)).filter fun i => b i = true

private theorem two_extra :
    ∀ b : Fin 8 → Bool, (marks b).card ≤ 3 →
      ∃ i j : Fin 8, i ≠ j ∧ b i = false ∧ b (i+1) = false ∧
        b j = false ∧ b (j+1) = false := by decide +kernel

private theorem no_two_reverse :
    ∀ i j : Fin 8, ¬ (i = j+1 ∧ i+1 = j) := by decide

theorem c8_free : ¬ ∃ v : Fin 13, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 := by
  intro cyc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mpr cyc
  let b (i : Fin 8) := decide (a (f i))
  have cardA : (marks b).card ≤ 3 := by
    let B := (univ : Finset (Fin 13)).filter a
    have hB : B.card = 3 := by decide
    have hsub : (marks b).image f ⊆ B := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true (mem_filter.mp hi).2⟩
    have hi : ((marks b).image f).card = (marks b).card :=
      card_image_of_injective _ inj
    have hc := card_le_card hsub
    omega
  have narrow (i : Fin 8) : (f i).val < 9 := by
    by_contra! hi
    have h := leaf_unique_neighbor (f i) (f (i+1)) (f (i-1)) hi
      (hf (adj_next i)) (hf (adj_prev i))
    exact ne_prev_next i (inj h)
  have adj (i : Fin 8) := hf (adj_next i)
  obtain ⟨i,j,hij,hbi,hbi',hbj,hbj'⟩ := two_extra b cardA
  have pi := extra_pair (f i) (f (i+1)) (narrow i) (narrow (i+1))
    (of_decide_eq_false hbi) (of_decide_eq_false hbi') (adj i)
  have pj := extra_pair (f j) (f (j+1)) (narrow j) (narrow (j+1))
    (of_decide_eq_false hbj) (of_decide_eq_false hbj') (adj j)
  rcases pi with ⟨hi,hi'⟩ | ⟨hi,hi'⟩ <;> rcases pj with ⟨hj,hj'⟩ | ⟨hj,hj'⟩
  · exact hij (inj (hi.trans hj.symm))
  · exact no_two_reverse i j ⟨inj (hi.trans hj'.symm), inj (hi'.trans hj.symm)⟩
  · exact no_two_reverse i j ⟨inj (hi.trans hj'.symm), inj (hi'.trans hj.symm)⟩
  · exact hij (inj (hi.trans hj.symm))

#print axioms cap
#print axioms exact_at
#print axioms card
#print axioms strong_edges
#print axioms c8_free
end C8Deg6Witness
