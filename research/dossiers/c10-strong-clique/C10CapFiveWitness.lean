import Mathlib

namespace C10CapFiveWitness
open Finset
set_option maxHeartbeats 0

def A (u : Fin 11) : Prop := u.val < 5
def B (u : Fin 11) : Prop := 5 ≤ u.val ∧ u.val < 9
instance (u) : Decidable (A u) := by unfold A; infer_instance
instance (u) : Decidable (B u) := by unfold B; infer_instance
def S (u v : Fin 11) : Prop :=
  (A u ∧ B v) ∨ (B u ∧ A v) ∨
  (u = 0 ∧ v = 9) ∨ (u = 9 ∧ v = 0) ∨
  (u = 1 ∧ v = 10) ∨ (u = 10 ∧ v = 1)
def R (u v : Fin 11) : Prop :=
  S u v ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 9)
instance (u v) : Decidable (S u v) := by unfold S; infer_instance
instance (u v) : Decidable (R u v) := by unfold R; infer_instance

def H : SimpleGraph (Fin 11) where
  Adj := S
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
def G : SimpleGraph (Fin 11) where
  Adj := R
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (R _ _))
instance : DecidableRel H.Adj := fun _ _ => inferInstanceAs (Decidable (S _ _))
theorem cap : ∀ v, G.degree v ≤ 5 := by decide +kernel
theorem exact_at : G.degree (0 : Fin 11) = 5 := by decide +kernel
theorem card : H.edgeFinset.card = 22 := by decide +kernel
theorem sub : H ≤ G := by
  intro u v h
  exact Or.inl h
theorem strong_edges : ∀ a b c d : Fin 11, H.Adj a b → H.Adj c d →
    a=c ∨ a=d ∨ b=c ∨ b=d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d :=
  by decide +kernel

def col (u : Fin 11) : Bool := decide (A u ∨ u = 10)
private theorem adj_next : ∀ i : Fin 10, (SimpleGraph.cycleGraph 10).Adj i (i+1) := by decide
private theorem adj_prev : ∀ i : Fin 10, (SimpleGraph.cycleGraph 10).Adj i (i-1) := by decide
private theorem diff : ∀ i : Fin 10, i+1 ≠ i-1 := by decide
private theorem not_reverse : ∀ i j : Fin 10, ¬(i=j+1 ∧ i+1=j) := by decide
private theorem same_edge : ∀ u v, G.Adj u v → col u = col v →
    (u = 1 ∧ v = 10) ∨ (u = 10 ∧ v = 1) := by decide +kernel
private theorem ten_neighbors : ∀ x, G.Adj 10 x → x = 1 ∨ x = 9 := by decide +kernel
private theorem nine_neighbors : ∀ x, G.Adj 9 x → x = 0 ∨ x = 10 := by decide +kernel
private theorem ten_one_col : col 10 = col 1 := by decide
private theorem core_alt : ∀ x y, x ≠ 9 → x ≠ 10 → y ≠ 9 → y ≠ 10 → G.Adj x y →
    decide (B x) ≠ decide (B y) := by decide +kernel
private theorem no_single_constant_ring :
    ∀ b : Fin 10 → Bool, (∀ i j, b i = b (i+1) → b j = b (j+1) → i=j) →
      ∀ i, b i ≠ b (i+1) := by decide +kernel
def marks (b : Fin 10 → Bool) := (univ : Finset (Fin 10)).filter fun i => b i = true
private theorem alternating_count :
    ∀ b : Fin 10 → Bool, (∀ i, b i ≠ b (i+1)) → (marks b).card = 5 := by decide +kernel

theorem c10_free : ¬ ∃ x : Fin 11, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 10 := by
  intro cyc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2<10)).mpr cyc
  have one (i j : Fin 10) (hi : col (f i) = col (f (i+1)))
      (hj : col (f j) = col (f (j+1))) : i=j := by
    rcases same_edge _ _ (hf (adj_next i)) hi with ⟨a,b⟩ | ⟨a,b⟩ <;>
      rcases same_edge _ _ (hf (adj_next j)) hj with ⟨c,d⟩ | ⟨c,d⟩
    · exact inj (a.trans c.symm)
    · exact (not_reverse i j ⟨inj (a.trans d.symm), inj (b.trans c.symm)⟩).elim
    · exact (not_reverse i j ⟨inj (a.trans d.symm), inj (b.trans c.symm)⟩).elim
    · exact inj (a.trans c.symm)
  have alt := no_single_constant_ring (fun i => col (f i)) one
  have without10 (i : Fin 10) : f i ≠ 10 := by
    intro hi
    have hn := hf (adj_next i)
    have hp := hf (adj_prev i)
    rw [hi] at hn hp
    have ap : i-1+1 = i := by abel
    have pn : f (i+1) ≠ 1 := by
      intro h
      exact alt i (by change col (f i) = col (f (i+1)); simpa only [hi,h] using ten_one_col)
    have pp : f (i-1) ≠ 1 := by
      intro h
      exact alt (i-1) (by change col (f (i-1)) = col (f (i-1+1)); simpa only [ap,hi,h] using ten_one_col.symm)
    have n9 := (ten_neighbors _ hn).resolve_left pn
    have p9 := (ten_neighbors _ hp).resolve_left pp
    exact diff i (inj (n9.trans p9.symm))
  have without9 (i : Fin 10) : f i ≠ 9 := by
    intro hi
    have hn := hf (adj_next i)
    have hp := hf (adj_prev i)
    rw [hi] at hn hp
    have n0 := (nine_neighbors _ hn).resolve_right (without10 _)
    have p0 := (nine_neighbors _ hp).resolve_right (without10 _)
    exact diff i (inj (n0.trans p0.symm))
  let b : Fin 10 → Bool := fun i => decide (B (f i))
  have count : (marks b).card = 5 := alternating_count b (fun i =>
    core_alt _ _ (without9 _) (without10 _) (without9 _) (without10 _) (hf (adj_next i)))
  let small := (univ : Finset (Fin 11)).filter B
  have hs : small.card = 4 := by decide
  have included : (marks b).image f ⊆ small := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true (mem_filter.mp hi).2⟩
  have inequality := card_le_card included
  rw [card_image_of_injective _ (show Function.Injective f from inj),count,hs] at inequality
  omega

#print axioms cap
#print axioms exact_at
#print axioms card
#print axioms sub
#print axioms strong_edges
#print axioms c10_free
end C10CapFiveWitness
