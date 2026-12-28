import MathProofs.Erdos151.RamseySixReach
import MathProofs.Erdos151.RamseyQuadSlots
import MathProofs.Erdos151.RamseyBlankDeficit

/-! At four blanks, 24 private vertices and 39 incidences a quad
would consume the entire gain. Its distant vertices must belong
to the positive support. A neighbor of the quad cannot meet another
vertex of degree five, so every further positive contact has weight one. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.QuadReach
open Frozen SixPairs Heavy

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

private theorem free : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 → gain i d = 0 →
    (d ≤ 7 → 2 ≤ i) ∧ (6 ≤ d → i ≤ 2) := by decide +kernel

theorem zero_elsewhere (h : Rows A L) (i : x ∈ quads L) (cap : gains A L ≤ 6) :
    ∀ z, z ≠ x →
      ((neighborsIn A univ z).card ≤ 7 → 2 ≤ (L z).card) ∧
      (6 ≤ (neighborsIn A univ z).card → (L z).card ≤ 2) := by
  intro z ne
  have four : (L x).card = 4 := (mem_filter.mp i).2
  have bound := sum_le_sum_of_subset
    (f := fun v => gain (L v).card (neighborsIn A univ v).card)
    (subset_univ ({z,x} : Finset Point))
  rw [sum_pair ne,four,quad_degree h i,show gain 4 5 = 6 by decide] at bound
  unfold gains at cap
  have lo := min_five h.thin z
  have hi := h.degree z
  exact free _ (by omega) _ (h.thin.deg (mem_univ z)) lo hi (by omega)

theorem next_load (h : Rows A L) (i : x ∈ quads L) (cap : gains A L ≤ 6)
    (edge : A.Adj x y) (j : y ∈ (supportOf fun z => extra (L z).card).erase x)
    (t : (blank L).card = 4) (p : (once L).card = 24)
    (s : (∑ v, (L v).card) = 39) :
    let w := fun z => extra (L z).card
    load A w (((supportOf w).erase x).erase y) y ≤ 2 := by
  let w := fun z => extra (L z).card
  let U := supportOf w
  change y ∈ U.erase x at j
  let W := (U.erase x).erase y
  let F := distant A univ x
  have five := quad_degree h i
  have far : 2 ≤ F.card := by
    obtain ⟨need,upper⟩ := distant_five h.thin five
    have limit := h.thin.private_total (mem_univ x)
    rw [five] at limit
    have := h.budget
    unfold F
    omega
  have ux : x ∈ U := mem_filter.mpr ⟨mem_univ _,by simp [w,extra,(mem_filter.mp i).2]⟩
  have sub : F ⊆ W := by
    intro z j
    obtain ⟨_,ne,no⟩ := mem_dual.mp (mem_filter.mp j).1
    have pos := (zero_elsewhere h i cap z ne).1 (distant_degree h.thin j)
    have zy : z ≠ y := by rintro rfl; exact no edge
    exact mem_erase.mpr ⟨zy,mem_erase.mpr ⟨ne,
      mem_filter.mpr ⟨mem_univ _,show 0 < (L z).card - 1 by omega⟩⟩⟩
  have dis : Disjoint F (neighborsIn A W y) := disjoint_left.mpr fun z j k =>
    distant_apart j y edge (mem_neighbors.mp k).2.symm
  have unit (z) (j : z ∈ neighborsIn A W y) : w z = 1 := by
    obtain ⟨a,e⟩ := mem_neighbors.mp j
    obtain ⟨ne,u⟩ := mem_erase.mp (mem_erase.mp a).2
    have pos : 0 < (L z).card - 1 := (mem_filter.mp u).2
    have six : 6 ≤ (neighborsIn A univ z).card := by
      by_contra! small
      have common : 0 < (label A univ z x).card :=
        card_pos.mpr ⟨y,mem_label.mpr ⟨mem_univ _,e.symm,edge⟩⟩
      have := LowPairs.common h.thin ne (show (neighborsIn A univ z).card ≤ 5 by omega)
        five.le (by decide)
      omega
    have := (zero_elsewhere h i cap z ne).2 six
    change (L z).card - 1 = 1
    omega
  have size : U.card = 6 := by unfold U w; rw [LowPairs.extra_support,t,p]
  have bound := card_le_card (union_subset sub
    (show neighborsIn A W y ⊆ W from filter_subset _ _))
  rw [card_union_of_disjoint dis] at bound
  change load A w W y ≤ 2
  rw [load,sum_congr rfl unit,sum_const,smul_eq_mul,mul_one]
  have count : W.card = 4 := by
    unfold W
    rw [card_erase_of_mem j,card_erase_of_mem ux,size]
  omega

end Erdos151.MarkSums.QuadReach
