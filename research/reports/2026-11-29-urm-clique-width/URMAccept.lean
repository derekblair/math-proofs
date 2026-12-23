import URMFinite
import URMGraph
import URMRecords

namespace URMPortEncoding.Machine
open URMCliquePorts
variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype V]

/-- Supply a decidable copy of the final graph. Joins can occur after the
record which first pairs two vertices. -/
def accept (G : V → V → Prop) [DecidableRel G] (t : Term V L)
    (rs : List (Finset (L × L))) : Finset (V → V) :=
  (candidates t Finset.univ rs).filter fun p =>
    (∀ x, G x (p x)) ∧ Monadic.test G p Monadic.sentence Fin.elim0 Fin.elim0 = true

theorem accept_spec (G : V → V → Prop) [DecidableRel G] (t : Term V L)
    (ok : t.Valid) (all : t.support = Set.univ) (graph : G = t.edge)
    (sym : ∀ ⦃x y⦄, G x y → G y x)
    (side : V → Prop) (cross : ∀ ⦃x y⦄, G x y → (side x ↔ ¬ side y))
    (rs : List (Finset (L × L))) (p : V → V) :
    p ∈ accept G t rs ↔ UniqueMate G p ∧ stream p t = rs := by
  subst G
  simp only [accept,candidates,Finset.mem_filter,Finset.mem_univ,true_and,
    not_true_eq_false,iff_false,Monadic.test_bridges]
  constructor
  · rintro ⟨⟨inv,ne,_,eq⟩,adj,b⟩
    exact ⟨unique_of_bridges ⟨inv,ne,adj⟩ b,eq⟩
  · rintro ⟨h,eq⟩
    exact ⟨⟨h.1.inv,h.1.ne,evaluate_closed t ok all sym h,eq⟩,h.1.edge,
      bridges_of_bipartite h sym side cross⟩

end URMPortEncoding.Machine
