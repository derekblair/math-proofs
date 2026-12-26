import MathProofs.Erdos151.CliqueReduction
import MathProofs.Erdos151.RamseyAllH13

/-! The local edge condition allows overlapping maximal cliques
of unbounded size. The bound only uses the lower half of H = 13. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V]

/-- A vertex on at most four live edges has at most one live neighbor
outside the four-clique. Choose a partner missing it if possible. -/
theorem FourCliqueCondition.of_live {G : SimpleGraph V}
    (low : ∀ Q : Finset V, G.IsNClique 4 Q → ∃ x ∈ Q, (liveLink G univ x).card ≤ 4) :
    FourCliqueCondition G := by
  intro Q h
  obtain ⟨x,i,cap⟩ := low Q h
  let P := Q.erase x
  let D := liveLink G univ x \ P
  have size : P.card = 3 := by unfold P; rw [card_erase_of_mem i,h.2]
  have live {w y} (j : y ∈ P) (a : G.Adj x w) (b : G.Adj y w) :
      w ∈ liveLink G univ x := by
    have xy := h.1 i (mem_erase.mp j).2 (mem_erase.mp j).1.symm
    exact mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,a⟩,
      fun f => (mem_filter.mp f).2.2 ⟨y,xy,b.symm⟩⟩
  have sub : P ⊆ liveLink G univ x := by
    intro w m
    have n : 0 < (P.erase w).card := by rw [card_erase_of_mem m,size] <;> decide
    obtain ⟨y,j⟩ := card_pos.mp n
    obtain ⟨ne,k⟩ := mem_erase.mp j
    obtain ⟨wx,u⟩ := mem_erase.mp m
    exact live k (h.1 i u wx.symm) (h.1 (mem_erase.mp k).2 u ne)
  have one : D.card ≤ 1 := by
    unfold D
    rw [card_sdiff_of_subset sub,size]
    omega
  by_cases all : ∀ w ∈ D, ∀ z ∈ Q, G.Adj z w
  · obtain ⟨y,j⟩ := card_pos.mp (show 0 < P.card by omega)
    refine ⟨x,i,y,(mem_erase.mp j).2,(mem_erase.mp j).1.symm,?_⟩
    intro z m w a b ne
    by_cases k : w ∈ P
    · exact h.1 m (mem_erase.mp k).2 ne
    exact all w (mem_sdiff.mpr ⟨live j a b,k⟩) z m
  push Not at all
  obtain ⟨v,d,y,j,miss⟩ := all
  have xv : G.Adj x v := (mem_neighbors.mp (mem_sdiff.mp (mem_sdiff.mp d).1).1).2
  have ne : y ≠ x := by rintro rfl; exact miss xv
  refine ⟨x,i,y,j,ne.symm,?_⟩
  intro z m w a b zw
  by_cases k : w ∈ P
  · exact h.1 m (mem_erase.mp k).2 zw
  have wd : w ∈ D := mem_sdiff.mpr ⟨live (y := y) (mem_erase.mpr ⟨ne,j⟩) a b,k⟩
  have eq : w = v := card_le_one_iff.mp one wd d
  exact (miss (eq ▸ b)).elim

theorem bound_of_four_cliques (G : SimpleGraph V) (p : FourCliqueCondition G)
    (h : Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  p.transfer fun H _ hk => free_of_forces13 H hk h

end Erdos151
