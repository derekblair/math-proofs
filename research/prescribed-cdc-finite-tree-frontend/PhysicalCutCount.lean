import RobustGraphLift
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace MarkedTreeCut.TreeOrientation

open SimpleGraph
open scoped BigOperators
universe u v
variable {V : Type u} {G : SimpleGraph V} [Fintype V]
variable {L : Type v} {ht : G.IsTree} {r : V}

def edgeCutWeight (side : V → Bool) : Sym2 V → Nat :=
  Sym2.lift ⟨fun x y => mismatch (side x) (side y),by
    intro x y
    have hh (a b : Bool) : mismatch a b = mismatch b a := by
      cases a <;> cases b <;> decide
    exact hh (side x) (side y)⟩

variable [Fintype G.edgeSet]

/-- The oriented sum counts every undirected physical tree edge once. -/
theorem orientedCut_eq_edge_sum (ht : G.IsTree) (r : V) (side : V → Bool) :
    belowCut ht r r side = ∑ e ∈ G.edgeFinset, edgeCutWeight side e := by
  classical
  unfold belowCut cutAt
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => Sym2.mk (a.1,a.2)) ?_ ?_ ?_ ?_
  · intro a ha
    have hm := (Finset.mem_sigma.mp ha).2
    exact mem_edgeFinset.mpr ((mem_children _ _ _ _).mp hm).1
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
    rcases (Sym2.eq_iff.mp he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · have h1 := ((mem_children _ _ _ _).mp (Finset.mem_sigma.mp ha).2).2
      have h2 := ((mem_children _ _ _ _).mp (Finset.mem_sigma.mp hb).2).2
      change depth ht r b = depth ht r a + 1 at h1
      change depth ht r a = depth ht r b + 1 at h2
      omega
  · refine Sym2.ind ?_
    intro a b he
    have h := mem_edgeFinset.mp he
    rcases adjacent_depth ht r h with hb|hb
    · have hmem : (⟨a,b⟩ : Σ _ : V, V) ∈ (downSet ht r r).sigma (children ht r) :=
        Finset.mem_sigma.mpr ⟨(mem_downSet _ _).mpr (below_root ht r a),
          (mem_children _ _ _ _).mpr ⟨h,hb⟩⟩
      exact ⟨_,hmem,rfl⟩
    · have hmem : (⟨b,a⟩ : Σ _ : V, V) ∈ (downSet ht r r).sigma (children ht r) :=
        Finset.mem_sigma.mpr ⟨(mem_downSet _ _).mpr (below_root ht r b),
          (mem_children _ _ _ _).mpr ⟨h.symm,hb⟩⟩
      exact ⟨_,hmem,Sym2.eq_swap⟩
  · intro a ha
    rfl

variable [∀ v, Fintype (G.neighborSet v)]

theorem robust_of_physical_cuts (m : V → L)
    {x : V} {t : Branch V} (shape : Shape ht r x t)
    (hh : ∀ y, G.Adj r y ↔ y=x)
    (legit : ∀ (marks : L → Bool) (side : V → Bool),
      (∃ i j, marks i ≠ marks j) →
      (∀ y, G.degree y=1 → side y=marks (m y)) →
      4 ≤ ∑ e ∈ G.edgeFinset, edgeCutWeight side e) :
    Robust (.leaf (m r)) (relabel m t) := by
  apply robust_of_oriented_cuts m shape hh
  intro marks side h hs
  rw [orientedCut_eq_edge_sum]
  exact legit marks side h hs

#print axioms orientedCut_eq_edge_sum
#print axioms robust_of_physical_cuts
end MarkedTreeCut.TreeOrientation
