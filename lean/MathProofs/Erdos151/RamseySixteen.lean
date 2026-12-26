import MathProofs.Erdos151.RamseySixteenRows
import MathProofs.Erdos151.RamseyPrivate

/-! The cap-five floor at sixteen. The four distant vertices have
degree four in the cut. A three-vertex row can send at most three
edges to them but needs at least five. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v w z : V}

namespace Tight16

theorem other_four (h : Tight16 G S) (m : v ∈ S) (d : (neighborsIn G S v).card = 3)
    (i : w ∈ neighborsIn G S v) (t : (neighborsIn G S w).card = 3)
    (q : z ∈ dual G S v) : (neighborsIn G S z).card = 4 := by
  obtain ⟨sw,a⟩ := mem_neighbors.mp i
  obtain ⟨sz,zv,no⟩ := mem_dual.mp q
  have j : w ∈ S.erase v := mem_erase.mpr ⟨a.ne.symm,sw⟩
  have k : z ∈ (S.erase v).erase w :=
    mem_erase.mpr ⟨by rintro rfl; exact no a,mem_erase.mpr ⟨zv,sz⟩⟩
  have each (x) (u : x ∈ (S.erase v).erase w) :=
    h.maximum (mem_erase.mp (mem_erase.mp u).2).2
  by_contra ne
  have strict := sum_lt_sum each ⟨z,k,lt_of_le_of_ne (each z k) ne⟩
  rw [sum_const,smul_eq_mul,card_erase_of_mem j,card_erase_of_mem m,h.size] at strict
  have e := h.edges
  unfold mass at e
  rw [← add_sum_erase _ _ m,← add_sum_erase _ _ j] at e
  omega

theorem impossible (h : Tight16 G S) : False := by
  obtain ⟨v,m,d⟩ := h.low
  obtain ⟨w,i,t,_,other⟩ := h.partner m d
  obtain ⟨a,j⟩ := card_pos.mp (show 0 < ((neighborsIn G S v).erase w).card by
    rw [card_erase_of_mem i,d]; decide)
  have u := (mem_erase.mp j).2
  have size : (neighborsIn G (dual G S v) a).card = 3 := by
    have := h.thin.row_size m u
    have := other a j
    omega
  have small (x) (p : x ∈ neighborsIn G (dual G S v) a) :=
    h.maximum (mem_dual.mp (mem_neighbors.mp p).1).1
  obtain ⟨cap,dis,ind⟩ := h.row_cap m d u small
  have lower := cap.into_maximum size ind dis
  rw [incidence_flip] at lower
  obtain ⟨n,e,_⟩ := h.cut m d
  have each (x) (p : x ∈ neighborsIn G (dual G S v) a) :
      (neighborsIn G (distant G S v) x).card ≤ 1 := by
    have three := (h.private_row m d u p (small x p)).2
    apply le_trans _ ((h.thin.away m).high12 n e (mem_neighbors.mp p).1 three)
    apply card_le_card
    intro y r
    obtain ⟨s,adj⟩ := mem_neighbors.mp r
    obtain ⟨q,zero⟩ := mem_filter.mp s
    have := h.other_four m d i t q
    have := degree_split q
    exact mem_filter.mpr ⟨mem_neighbors.mpr ⟨q,adj⟩,by omega⟩
  have upper := sum_le_sum each
  rw [sum_const,smul_eq_mul,size] at upper
  have := h.distant_lower m d
  omega

end Tight16

theorem Thin.sixteen (h : Thin G S 5) (n : S.card = 16) : 64 ≤ mass G S := by
  have bound := (edge_bounds 5 (by decide) h).2
  rw [n] at bound
  change 62 ≤ mass G S at bound
  obtain ⟨_,even⟩ := mass_even G S
  by_contra! small
  exact Tight16.impossible ⟨h,n,by omega⟩

end Erdos151
