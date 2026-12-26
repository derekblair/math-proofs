import MathProofs.Erdos151.RamseyDensity

/-! In a triangle-free seven-set of independence number at most three,
two vertices of degree three force at least eight edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {x y w : V}

private theorem common_of_three (h : Thin G S 3) (m : w ∈ S) (i : x ∈ dual G S w)
    (d : 3 ≤ (neighborsIn G S x).card) :
    ∃ z ∈ neighborsIn G S w, G.Adj x z := by
  by_contra! no
  have sub : neighborsIn G S x ⊆ neighborsIn G (dual G S w) x := by
    intro z j
    obtain ⟨u,e⟩ := mem_neighbors.mp j
    refine mem_neighbors.mpr ⟨mem_dual.mpr ⟨u,?_,?_⟩,e⟩
    · rintro rfl
      exact (mem_dual.mp i).2.2 e.symm
    · exact fun f => no z (mem_neighbors.mpr ⟨u,f⟩) e
  have := (card_le_card sub).trans ((h.away m).deg i)
  omega

theorem Thin.seven_pair (h : Thin G S 3) (seven : S.card = 7)
    (mx : x ∈ S) (my : y ∈ S) (ne : x ≠ y)
    (dx : 3 ≤ (neighborsIn G S x).card) (dy : 3 ≤ (neighborsIn G S y).card) :
    16 ≤ mass G S := by
  let R := (S.erase x).erase y
  have sy : y ∈ S.erase x := mem_erase.mpr ⟨ne.symm,my⟩
  have sub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have five : R.card = 5 := by
    rw [show R = (S.erase x).erase y from rfl,card_erase_of_mem sy,card_erase_of_mem mx,seven]
  have ex := mass_erase G mx
  have ey : mass G R + 2 * (neighborsIn G (S.erase x) y).card = mass G (S.erase x) :=
    mass_erase G sy
  have eq : neighborsIn G (S.erase x) y = (neighborsIn G S y).erase x := by
    ext u
    simp only [mem_neighbors,mem_erase,and_assoc]
  rw [eq] at ey
  by_cases e : G.Adj x y
  · rw [card_erase_of_mem (mem_neighbors.mpr ⟨mx,e.symm⟩)] at ey
    have more : (neighborsIn G S x ∪ neighborsIn G S y).card < S.card := by
      have := card_union_le (neighborsIn G S x) (neighborsIn G S y)
      have := h.deg mx
      have := h.deg my
      omega
    obtain ⟨w,m,out⟩ := exists_mem_notMem_of_card_lt_card more
    have nx : ¬ G.Adj x w := fun t => out (mem_union_left _ (mem_neighbors.mpr ⟨m,t⟩))
    have ny : ¬ G.Adj y w := fun t => out (mem_union_right _ (mem_neighbors.mpr ⟨m,t⟩))
    have wx : w ≠ x := by rintro rfl; exact ny e.symm
    have wy : w ≠ y := by rintro rfl; exact nx e
    have wr : w ∈ R := mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wx,m⟩⟩
    have into : neighborsIn G S w ⊆ neighborsIn G R w := by
      intro z j
      obtain ⟨u,t⟩ := mem_neighbors.mp j
      exact mem_neighbors.mpr ⟨mem_erase.mpr ⟨fun a => ny (a ▸ t.symm),
        mem_erase.mpr ⟨fun a => nx (a ▸ t.symm),u⟩⟩,t⟩
    obtain ⟨a,i,p⟩ := common_of_three h m
      (mem_dual.mpr ⟨mx,wx.symm,fun t => nx t.symm⟩) dx
    obtain ⟨b,j,q⟩ := common_of_three h m
      (mem_dual.mpr ⟨my,wy.symm,fun t => ny t.symm⟩) dy
    have distinct : a ≠ b := by
      rintro rfl
      exact h.tf mx my (mem_neighbors.mp i).1 e p q
    have deg : 1 < (neighborsIn G R w).card :=
      one_lt_card.mpr ⟨a,into i,b,into j,distinct⟩
    have low := (edge_bounds 3 (by decide) ((h.restrict sub).restrict (erase_subset w R))).2
    rw [card_erase_of_mem wr,five] at low
    change 2 ≤ mass G (R.erase w) at low
    have := mass_erase G wr
    omega
  · rw [erase_eq_of_notMem (show x ∉ neighborsIn G S y from
      fun m => e (mem_neighbors.mp m).2.symm)] at ey
    have low := (edge_bounds 3 (by decide) (h.restrict sub)).2
    rw [five] at low
    change 4 ≤ mass G R at low
    omega

end Erdos151
