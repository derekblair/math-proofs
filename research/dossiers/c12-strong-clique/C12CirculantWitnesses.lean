import Mathlib
set_option maxHeartbeats 0
set_option maxRecDepth 50000
namespace C12CirculantWitnesses

theorem no_cycle_of_small_order {n : Nat} (small : n < 12) (G : SimpleGraph (Fin n)) :
    ¬ ∃ x : Fin n, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 12 := by
  intro h
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2<12)).mpr h
  have c := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at c
  omega

#print axioms no_cycle_of_small_order

namespace Cap5
def table : List (List (Fin 11)) := [[1, 4, 7, 10], [0, 2, 5, 8, 10], [1, 3, 4, 6, 9], [2, 4, 5, 7, 10], [0, 2, 3, 5, 8], [1, 3, 4, 6, 9], [2, 5, 7, 8, 10], [0, 3, 6, 8, 9], [1, 4, 6, 7, 9], [2, 5, 7, 8, 10], [0, 1, 3, 6, 9]]
def N (u : Fin 11) : List (Fin 11) := table[u.val]!
def G : SimpleGraph (Fin 11) where
  Adj u v := v ∈ N u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (v ∈ N u))
theorem cap : ∀ v, G.degree v ≤ 5 := by decide +kernel
theorem exact_cap : G.degree (1 : Fin 11) = 5 := by decide +kernel
theorem card : G.edgeFinset.card = 27 := by decide +kernel
theorem strong : ∀ a b c d : Fin 11, G.Adj a b → G.Adj c d →
  a=c ∨ a=d ∨ b=c ∨ b=d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by
  decide +kernel
theorem c12_free :
  ¬ ∃ x : Fin 11, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 12 :=
  no_cycle_of_small_order (by decide) G
#print axioms cap
#print axioms exact_cap
#print axioms card
#print axioms strong
#print axioms c12_free
end Cap5

namespace Cap6
def table : List (List (Fin 11)) := [[1, 2, 4, 7, 9, 10], [0, 2, 3, 5, 8, 10], [0, 1, 3, 4, 6, 9], [1, 2, 4, 5, 7, 10], [0, 2, 3, 5, 6, 8], [1, 3, 4, 6, 7, 9], [2, 4, 5, 7, 8, 10], [0, 3, 5, 6, 8, 9], [1, 4, 6, 7, 9, 10], [0, 2, 5, 7, 8, 10], [0, 1, 3, 6, 8, 9]]
def N (u : Fin 11) : List (Fin 11) := table[u.val]!
def G : SimpleGraph (Fin 11) where
  Adj u v := v ∈ N u
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (v ∈ N u))
theorem cap : ∀ v, G.degree v ≤ 6 := by decide +kernel
theorem exact_cap : G.degree (1 : Fin 11) = 6 := by decide +kernel
theorem card : G.edgeFinset.card = 33 := by decide +kernel
theorem strong : ∀ a b c d : Fin 11, G.Adj a b → G.Adj c d →
  a=c ∨ a=d ∨ b=c ∨ b=d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by
  decide +kernel
theorem c12_free :
  ¬ ∃ x : Fin 11, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 12 :=
  no_cycle_of_small_order (by decide) G
#print axioms cap
#print axioms exact_cap
#print axioms card
#print axioms strong
#print axioms c12_free
end Cap6
end C12CirculantWitnesses
