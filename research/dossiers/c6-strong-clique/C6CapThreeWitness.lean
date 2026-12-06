import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace C6CapThreeWitness

def rows : Array Nat := #[66,21,42,84,42,20,9]

def R (i j : Fin 7) : Prop := (rows[i.val]!).testBit j.val = true
instance (i j : Fin 7) : Decidable (R i j) := by unfold R; infer_instance

def G : SimpleGraph (Fin 7) where
  Adj := R
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (R _ _))

def extra (i j : Fin 7) : Prop := (i = 0 ∧ j = 6) ∨ (i = 6 ∧ j = 0)
instance (i j : Fin 7) : Decidable (extra i j) := by unfold extra; infer_instance
def selected (i j : Fin 7) : Prop := R i j ∧ ¬ extra i j
instance (i j : Fin 7) : Decidable (selected i j) := by unfold selected; infer_instance

def H : SimpleGraph (Fin 7) where
  Adj := selected
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel H.Adj := fun _ _ => inferInstanceAs (Decidable (selected _ _))

theorem sub : H ≤ G := fun _ _ h => h.1
theorem max_degree : (∀ v, G.degree v ≤ 3) ∧ G.degree (1 : Fin 7) = 3 := by decide +kernel
theorem card : H.edgeFinset.card = 8 := by decide +kernel
theorem strong_edges : ∀ a b c d : Fin 7, H.Adj a b → H.Adj c d →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by decide +kernel

-- Branch on the first six vertex labels only, checking consecutive adjacencies
-- before descending each finite quantifier. The last implication checks that
-- distinctness fails if the sixth edge closes the walk.
private theorem no_word :
    ∀ a b : Fin 7, R a b → ∀ c : Fin 7, R b c → ∀ d : Fin 7, R c d →
    ∀ e : Fin 7, R d e → ∀ f : Fin 7, R e f → R f a →
      a=b ∨ a=c ∨ a=d ∨ a=e ∨ a=f ∨ b=c ∨ b=d ∨ b=e ∨ b=f ∨
      c=d ∨ c=e ∨ c=f ∨ d=e ∨ d=f ∨ e=f := by decide +kernel

private theorem adj_next : ∀ i : Fin 6, (SimpleGraph.cycleGraph 6).Adj i (i+1) := by decide

theorem c6_free : ¬ ∃ v : Fin 7, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6 := by
  intro cyc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 6)).mpr cyc
  have eq := no_word (f 0) (f 1) (hf (adj_next 0)) (f 2) (hf (adj_next 1))
    (f 3) (hf (adj_next 2)) (f 4) (hf (adj_next 3)) (f 5) (hf (adj_next 4))
    (hf (adj_next 5))
  rcases eq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> have eq := congrArg Fin.val (inj h) <;> simp at eq

#print axioms sub
#print axioms max_degree
#print axioms card
#print axioms strong_edges
#print axioms c6_free

end C6CapThreeWitness
