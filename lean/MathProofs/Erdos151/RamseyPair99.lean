import MathProofs.Erdos151.RamseyHigh96

/-! Constraints on two nonadjacent roots. The common cut is independent
of deletion order. The smaller bipartite side satisfies Hall's inequalities
when the first degree reaches the independence cap. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96.Pair99
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {r x : V} {k : ℕ}

theorem swap (G : SimpleGraph V) (S : Finset V) (r x : V) :
    dual G (dual G S r) x = dual G (dual G S x) r := by
  ext y
  simp only [mem_dual]
  tauto

theorem reciprocal (i : r ∈ S) (j : x ∈ dual G S r)
    (eq : (neighborsIn G S r).card = (neighborsIn G S x).card) :
    (neighborsIn G (dual G S r) x).card = (neighborsIn G (dual G S x) r).card ∧
    Window94.score G (dual G S r) x = Window94.score G (dual G S x) r := by
  obtain ⟨m,ne,far⟩ := mem_dual.mp j
  have u : r ∈ dual G S x := mem_dual.mpr ⟨i,ne.symm,fun e => far e.symm⟩
  have a := dual_size (G := G) i
  have b := dual_size (G := G) m
  have c := dual_size (G := G) j
  have d := dual_size (G := G) u
  rw [swap G S r x] at c
  have same : (neighborsIn G (dual G S r) x).card =
      (neighborsIn G (dual G S x) r).card := by omega
  exact ⟨same,by rw [Window94.score,Window94.score,swap G S r x,same]⟩

theorem hall (h : Thin G S k) (i : r ∈ S) (j : x ∈ dual G S r)
    (full : (neighborsIn G S r).card = k) {B : Finset V}
    (sub : B ⊆ neighborsIn G (dual G S r) x) :
    B.card ≤ ((neighborsIn G S r \ neighborsIn G S x).filter
      fun a => ∃ b ∈ B, G.Adj b a).card := by
  have inc : B ⊆ dual G S r := sub.trans (filter_subset _ _)
  have ind := (neighbors_independent (h.restrict (show dual G S r ⊆ S from sdiff_subset)).tf j).subset sub
  let T := (neighborsIn G S r \ neighborsIn G S x).filter fun a => ∃ b ∈ B, G.Adj b a
  have covers : ∀ b ∈ B, label G S r b ⊆ T := by
    intro b l a m
    obtain ⟨u,e⟩ := mem_neighbors.mp m
    have no : a ∉ neighborsIn G S x := fun f =>
      neighbors_independent h.tf (mem_dual.mp j).1
        (mem_neighbors.mpr ⟨(mem_dual.mp (inc l)).1,(mem_neighbors.mp (sub l)).2⟩) f e
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨u,no⟩,b,l,e⟩
  have bound := h.substitute i inc ind covers
  rw [full,add_comm B.card] at bound
  exact Nat.le_of_add_le_add_left bound

end Erdos151.Window96.Pair99
