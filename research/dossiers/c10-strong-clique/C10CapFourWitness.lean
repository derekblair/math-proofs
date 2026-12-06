import Mathlib

set_option maxHeartbeats 0
namespace C10CapFourWitness

def R (a b : Fin 9) : Prop := b-a=1 ∨ b-a=3 ∨ a-b=1 ∨ a-b=3
instance (a b : Fin 9) : Decidable (R a b) := by unfold R; infer_instance
def G : SimpleGraph (Fin 9) where
  Adj := R
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (R _ _))
theorem degree : ∀ v, G.degree v = 4 := by decide +kernel
theorem card : G.edgeFinset.card = 18 := by decide +kernel
theorem strong_edges : ∀ a b c d : Fin 9, G.Adj a b → G.Adj c d →
    a=c ∨ a=d ∨ b=c ∨ b=d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d :=
  by decide +kernel

theorem c10_free : ¬ ∃ x : Fin 9, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 10 := by
  intro h
  obtain ⟨⟨f,_⟩,hf⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2<10)).mpr h
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

#print axioms degree
#print axioms card
#print axioms strong_edges
#print axioms c10_free
end C10CapFourWitness
