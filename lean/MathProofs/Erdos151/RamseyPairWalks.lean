import MathProofs.Erdos151.RamseyPairFrequency
import MathProofs.Erdos151.RamseyTripleClasses

/-! In a neighborhood of a double, distinct double labels lie on
four marks. Each pair and its complement use two of six positions.
An overlap supplies a walk between disjoint labels. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.DoubleLabels
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x : Point}

theorem opposite_pairs (h : Rows A L) (two : ∀ y ∈ D, (L y).card = 2)
    (inj : Set.InjOn L ↑D) (x : Point) :
    (neighborsIn A D x).card ≤ Nat.choose (6-(L x).card) 2 := by
  have sub : (neighborsIn A D x).image L ⊆ (other (L x)).powersetCard 2 := by
    intro K i
    obtain ⟨y,j,rfl⟩ := mem_image.mp i
    obtain ⟨m,e⟩ := mem_neighbors.mp j
    exact mem_powersetCard.mpr ⟨fun _ a => mem_other.mpr fun b =>
      disjoint_left.mp (h.apart _ _ e) b a,two y m⟩
  have ni : Set.InjOn L ↑(neighborsIn A D x) :=
    fun _ i _ j => inj (mem_neighbors.mp i).1 (mem_neighbors.mp j).1
  have t := card_le_card sub
  rw [card_image_of_injOn ni,card_powersetCard,other,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at t
  exact t

theorem neighborhood (h : Rows A L) (two : ∀ y ∈ D, (L y).card = 2)
    (inj : Set.InjOn L ↑D) (m : x ∈ D) :
    2 * (neighborsIn A D x).card ≤ 6 + available L (neighborsIn A D x) := by
  let S := neighborsIn A D x
  let K := other (L x)
  let F := fun y => K \ L y
  have four : K.card = 4 := by
    rw [show K = univ \ L x from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,two x m]
  have ni : Set.InjOn L ↑S :=
    fun _ i _ j => inj (mem_neighbors.mp i).1 (mem_neighbors.mp j).1
  have inside (y) (i : y ∈ S) : L y ⊆ K :=
    fun _ a => mem_other.mpr fun b => disjoint_left.mp (h.apart _ _ (mem_neighbors.mp i).2) b a
  have back (y) (i : y ∈ S) : K \ F y = L y := by
    ext a
    simp only [F,mem_sdiff]
    have inK : a ∈ L y → a ∈ K := fun j => inside y i j
    tauto
  have fi : Set.InjOn F ↑S := by
    intro y i z j e
    apply ni i j
    rw [← back y i,← back z j,e]
  have sub : S.image F ∪ S.image L ⊆ K.powersetCard 2 := by
    intro B i
    rcases mem_union.mp i with l|r
    · obtain ⟨y,j,rfl⟩ := mem_image.mp l
      refine mem_powersetCard.mpr ⟨sdiff_subset,?_⟩
      rw [show F y = K \ L y from rfl,card_sdiff_of_subset (inside y j),four,
        two y (mem_neighbors.mp j).1]
    obtain ⟨y,j,rfl⟩ := mem_image.mp r
    exact mem_powersetCard.mpr ⟨inside y j,two y (mem_neighbors.mp j).1⟩
  let B := S.filter fun y => F y ∈ S.image L
  have overlap : S.image F ∩ S.image L ⊆ B.image F := by
    intro J i
    obtain ⟨a,b⟩ := mem_inter.mp i
    obtain ⟨y,j,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨j,b⟩,rfl⟩
  have seen (y) (i : y ∈ B) : 1 ≤ ∑ z ∈ S, apart L y z := by
    obtain ⟨z,j,eq⟩ := mem_image.mp (mem_filter.mp i).2
    have dis : Disjoint (L y) (L z) := by
      rw [eq]
      exact disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u
    have t := single_le_sum (f := apart L y) (fun _ _ => Nat.zero_le _) j
    rw [show apart L y z = 1 from if_pos dis] at t
    exact t
  have bound := (sum_le_sum seen).trans (sum_le_sum_of_subset
    (f := fun y => ∑ z ∈ S, apart L y z) (show B ⊆ S from filter_subset _ _))
  rw [sum_const,smul_eq_mul,mul_one] at bound
  have size := card_le_card sub
  rw [card_powersetCard,four] at size
  change (S.image F ∪ S.image L).card ≤ 6 at size
  have := (card_le_card overlap).trans card_image_le
  have eq := card_union_add_card_inter (S.image F) (S.image L)
  rw [card_image_of_injOn fi,card_image_of_injOn ni] at eq
  change 2 * S.card ≤ 6 + available L S
  unfold available
  omega

end Erdos151.MarkSums.DoubleLabels
