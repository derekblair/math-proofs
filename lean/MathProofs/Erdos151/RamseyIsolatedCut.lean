import MathProofs.Erdos151.RamseyDegreeTwo

/-! An alternative to the large (15,27) family. If none of the
cheaper cuts occurs at 21 vertices and 52 edges, a degree-six root
leaves an isolated edge in its fourteen-vertex cut. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

/-- The two vertices see each other and use up their entire degree
sum on this edge. -/
def IsolatedPair {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∃ B ⊆ T, B.card = 2 ∧ Uniform G B 1 ∧ (∑ x ∈ B, (neighborsIn G T x).card) ≤ 2

namespace Cut52

def limit (d : ℕ) : ℕ :=
  if d = 3 then 14 else if d = 4 then 19 else if d = 5 then 25 else 31

structure Narrow {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop where
  thin : Thin G S 6
  size : S.card = 21
  total : mass G S = 104
  bound : ∀ x ∈ S, rowsum G S x ≤ limit (neighborsIn G S x).card

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {x z : V}

def low (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => (neighborsIn G S x).card ≤ 4

def high (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => (neighborsIn G S x).card = 6

variable [Fintype V]

theorem Narrow.range (h : Narrow G S) (i : x ∈ S) :
    3 ≤ (neighborsIn G S x).card ∧ (neighborsIn G S x).card ≤ 6 := by
  have := (h.thin.away i).excludes (ramsey_six _)
  have := dual_size (G := G) i
  have := h.size
  exact ⟨by omega,h.thin.deg i⟩

/-- Summing 2R + 10d ≤ 50 + 2d² leaves ten units. Degrees three
and four consume ten and four units respectively. -/
theorem Narrow.slack (h : Narrow G S) :
    (low G S).card * 4 + (S.filter fun x => (neighborsIn G S x).card = 3).card * 6 ≤ 10 := by
  have table : ∀ d ≤ 6, 3 ≤ d →
      2 * limit d + 10*d + (if d ≤ 4 then 4 else 0) + (if d = 3 then 6 else 0) ≤
        50 + 2*(d*d) := by decide
  have each (v) (i : v ∈ S) :
      2 * rowsum G S v + 10*(neighborsIn G S v).card +
        (if (neighborsIn G S v).card ≤ 4 then 4 else 0) +
        (if (neighborsIn G S v).card = 3 then 6 else 0) ≤
        50 + 2*((neighborsIn G S v).card * (neighborsIn G S v).card) := by
    have := table _ (h.range i).2 (h.range i).1
    have := h.bound v i
    omega
  have t := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at t
  rw [← rowsum_total,h.size,← mass,h.total] at t
  unfold low
  omega

theorem Narrow.minimum (h : Narrow G S) (i : x ∈ S) : 4 ≤ (neighborsIn G S x).card := by
  by_contra! small
  have d : (neighborsIn G S x).card = 3 := by have := (h.range i).1; omega
  have a : x ∈ low G S := mem_filter.mpr ⟨i,by omega⟩
  have b := card_pos.mpr (show (S.filter fun y => (neighborsIn G S y).card = 3).Nonempty from
    ⟨x,mem_filter.mpr ⟨i,d⟩⟩)
  have few : (low G S).card ≤ 1 := by have := h.slack; omega
  have large (y) (j : y ∈ neighborsIn G S x) : 5 ≤ (neighborsIn G S y).card := by
    obtain ⟨s,e⟩ := mem_neighbors.mp j
    by_contra! bad
    exact e.ne (card_le_one_iff.mp few a (mem_filter.mpr ⟨s,by omega⟩))
  have := rowsum_minimum large
  have bound := h.bound x i
  rw [d] at bound
  change rowsum G S x ≤ 14 at bound
  omega

theorem Narrow.count (h : Narrow G S) (s : T ⊆ S) :
    (∑ v ∈ T, (neighborsIn G S v).card) + (T ∩ low G S).card =
      T.card * 5 + (T ∩ high G S).card := by
  have each (v) (i : v ∈ T) :
      (neighborsIn G S v).card + (if v ∈ low G S then 1 else 0) =
        5 + (if v ∈ high G S then 1 else 0) := by
    have := h.minimum (s i)
    have := (h.range (s i)).2
    simp only [low,high,mem_filter,s i,true_and]
    split_ifs <;> omega
  have eq := sum_congr rfl each
  rwa [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,← card_filter,
    filter_mem_eq_inter,filter_mem_eq_inter] at eq

theorem Narrow.local_count (h : Narrow G S) (v : V) :
    rowsum G S v + (neighborsIn G (low G S) v).card =
      (neighborsIn G S v).card * 5 + (neighborsIn G (high G S) v).card := by
  have eq (U : Finset V) (s : U ⊆ S) : neighborsIn G S v ∩ U = neighborsIn G U v := by
    ext y
    rw [mem_inter,mem_neighbors,mem_neighbors]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨s a.1,a.2⟩,a.1⟩⟩
  have t := h.count (show neighborsIn G S v ⊆ S from filter_subset _ _)
  rw [eq _ (show low G S ⊆ S from filter_subset _ _),
    eq _ (show high G S ⊆ S from filter_subset _ _)] at t
  exact t

theorem Narrow.low_data (h : Narrow G S) (i : x ∈ low G S) :
    (neighborsIn G S x).card = 4 ∧ (neighborsIn G (low G S) x).card = 1 ∧
      (neighborsIn G (high G S) x).card = 0 := by
  obtain ⟨s,le⟩ := mem_filter.mp i
  have d : (neighborsIn G S x).card = 4 := by have := h.minimum s; omega
  have b := h.bound x s
  rw [d] at b
  change rowsum G S x ≤ 19 at b
  have := h.local_count x
  have := dual_size (G := G) i
  have := h.slack
  omega

theorem Narrow.numbers (h : Narrow G S) :
    (low G S).card = 2 ∧ (high G S).card = 1 := by
  have t := h.count (Subset.refl S)
  rw [inter_eq_right.mpr (show low G S ⊆ S from filter_subset _ _),
    inter_eq_right.mpr (show high G S ⊆ S from filter_subset _ _),← mass,h.total,h.size] at t
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < (low G S).card by omega)
  have := (h.low_data i).2.1
  have := dual_size (G := G) i
  have := h.slack
  omega

theorem Narrow.at_high (h : Narrow G S) (j : z ∈ high G S) :
    low G S ⊆ dual G S z ∧ rowsum G S z = 30 ∧
      ∀ x ∈ neighborsIn G S z, 1 ≤ (neighborsIn G (low G S) x).card := by
  have dz := (mem_filter.mp j).2
  have sub : low G S ⊆ dual G S z := by
    intro v i
    obtain ⟨d,_,none⟩ := h.low_data i
    refine mem_dual.mpr ⟨(mem_filter.mp i).1,by rintro rfl; omega,?_⟩
    intro e
    have := card_pos.mpr (show (neighborsIn G (high G S) v).Nonempty from
      ⟨z,mem_neighbors.mpr ⟨j,e.symm⟩⟩)
    omega
  have five (x) (i : x ∈ neighborsIn G S z) : (neighborsIn G S x).card = 5 := by
    obtain ⟨s,e⟩ := mem_neighbors.mp i
    have no : x ∉ low G S := fun m => (mem_dual.mp (sub m)).2.2 e
    have ne : (neighborsIn G S x).card ≠ 6 := fun d =>
      e.ne (card_le_one_iff.mp h.numbers.2.le j (mem_filter.mpr ⟨s,d⟩))
    have := h.thin.deg s
    by_contra bad
    exact no (mem_filter.mpr ⟨s,by omega⟩)
  refine ⟨sub,?_,?_⟩
  · rw [rowsum,sum_congr rfl five,sum_const,smul_eq_mul,dz]
  intro x i
  obtain ⟨s,e⟩ := mem_neighbors.mp i
  have b := h.bound x s
  rw [five x i] at b
  change rowsum G S x ≤ 25 at b
  have := card_pos.mpr (show (neighborsIn G (high G S) x).Nonempty from
    ⟨z,mem_neighbors.mpr ⟨j,e.symm⟩⟩)
  have := h.local_count x
  have := five x i
  omega

theorem Narrow.isolated (h : Narrow G S) :
    ∃ z ∈ S, (dual G S z).card = 14 ∧ mass G (dual G S z) = 44 ∧
      IsolatedPair G (dual G S z) := by
  obtain ⟨z,j⟩ := card_pos.mp (show 0 < (high G S).card by rw [h.numbers.2]; decide)
  obtain ⟨s,d⟩ := mem_filter.mp j
  obtain ⟨sub,r,each⟩ := h.at_high j
  have := h.thin.mass_split s
  have := dual_size (G := G) s
  have := h.size
  have := h.total
  refine ⟨z,s,by omega,by omega,low G S,sub,h.numbers.1,fun _ i => (h.low_data i).2.1,?_⟩
  have cross := sum_le_sum each
  rw [sum_const,smul_eq_mul,d] at cross
  have dis : Disjoint (dual G S z) (neighborsIn G S z) :=
    disjoint_left.mpr fun _ i k => (mem_dual.mp i).2.2 (mem_neighbors.mp k).2
  have both : dual G S z ∪ neighborsIn G S z ⊆ S :=
    union_subset sdiff_subset (filter_subset _ _)
  have le := sum_le_sum_of_subset (f := fun x => (neighborsIn G (low G S) x).card) both
  rw [sum_union dis,incidence_flip G S,sum_congr rfl (show ∀ x ∈ low G S,
    (neighborsIn G S x).card = 4 from fun _ i => (h.low_data i).1),
    sum_const,smul_eq_mul,h.numbers.1] at le
  rw [incidence_flip]
  omega

end Cut52
end Erdos151
