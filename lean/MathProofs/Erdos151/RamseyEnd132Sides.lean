import MathProofs.Erdos151.RamseySixApartCover
import MathProofs.Erdos151.RamseyForkFull

/-! For six distinct doubles and a triple, two neighbors of the
triple determine its complementary three marks. Only one double
can see two such neighbors when the private groups are full. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.End132
open Frozen TripleBlocks SixPairs

variable {A : SimpleGraph Point} {L : Point → Label} {D B C : Finset Point} {x : Point}

private theorem five_crossings (tf : TriangleFreeOn A univ)
    (size : C.card + B.card = 6) (few : B.card ≤ 3) (lower : 2 ≤ B.card)
    (unique : (C.filter fun v => 2 ≤ (neighborsIn A B v).card).card ≤ 1)
    (many : 5 ≤ links A C B) : 4*B.card + mass A C + 2*links A C B ≤ 24 := by
  obtain ⟨v,i,high⟩ : ∃ v ∈ C, 2 ≤ (neighborsIn A B v).card := by
    by_contra! low
    have := sum_le_sum (s := C) fun z m => show (neighborsIn A B z).card ≤ 1 by
      have := low z m
      omega
    rw [sum_const,smul_eq_mul,mul_one] at this
    unfold links at many
    omega
  let R := C \ {v}
  have sub : ({v} : Finset Point) ⊆ C := singleton_subset_iff.mpr i
  have n : R.card = C.card - 1 := by unfold R; rw [card_sdiff_of_subset sub,card_singleton]
  have each (z) (m : z ∈ R) : (neighborsIn A B z).card ≤ 1 := by
    obtain ⟨j,out⟩ := mem_sdiff.mp m
    by_contra! big
    have eq : z = v := card_le_one_iff.mp unique (mem_filter.mpr ⟨j,big⟩)
      (mem_filter.mpr ⟨i,high⟩)
    exact out (mem_singleton.mpr eq)
  have split := links_add (G := A) (U := B) (show Disjoint R {v} from sdiff_disjoint)
  rw [show R ∪ {v} = C from sdiff_union_of_subset sub,
    show links A {v} B = (neighborsIn A B v).card by rw [links,sum_singleton]] at split
  have count := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one] at count
  change links A R B ≤ R.card at count
  have := card_le_card (show neighborsIn A B v ⊆ B from filter_subset _ _)
  have full : neighborsIn A B v = B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have none : (neighborsIn A R v).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z j
    obtain ⟨m,e⟩ := mem_neighbors.mp j
    have zero : (neighborsIn A B z).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro u k
      obtain ⟨b,f⟩ := mem_neighbors.mp k
      exact tf (mem_univ _) (mem_univ _) (mem_univ u) e
        (mem_neighbors.mp (full.symm.subset b)).2 f
    have strict := sum_lt_sum each ⟨z,m,by omega⟩
    rw [sum_const,smul_eq_mul,mul_one] at strict
    change links A R B < R.card at strict
    omega
  have parts := links_join (G := A) (show Disjoint R {v} from sdiff_disjoint)
  have zero : mass A {v} = 0 := links_independent (ActiveCuts.one_independent A v)
  rw [show R ∪ {v} = C from sdiff_union_of_subset sub,zero,links_flip A R {v},
    links,sum_singleton,none] at parts
  have cap := LowPairs.mass_bound tf R
  rcases (show R.card = 2 ∨ R.card = 3 by omega) with k|k <;> rw [k] at cap <;> omega

theorem double_bound (h : Rows A L) (n : (once L).card = 24)
    (size : D.card = 6) (two : ∀ z ∈ D, (L z).card = 2) (a : (L x).card = 3)
    (few : (neighborsIn A D x).card ≤ 3) :
    4*(neighborsIn A D x).card + mass A D ≤ 24 := by
  let B := neighborsIn A D x
  let C := D \ B
  have sub : B ⊆ D := filter_subset _ _
  have num : C.card + B.card = 6 := (card_sdiff_add_card_eq_card sub).trans size
  have inj : Set.InjOn L ↑D := by
    intro z i v j same
    by_contra ne
    exact distinct_pairs h (by omega) (mem_filter.mpr ⟨mem_univ _,two z i⟩)
      (mem_filter.mpr ⟨mem_univ _,two v j⟩) ne same
  have unique : (C.filter fun v => 2 ≤ (neighborsIn A B v).card).card ≤ 1 := by
    have inc : (C.filter fun v => 2 ≤ (neighborsIn A B v).card) ⊆ insidePairs L D (L x) :=
      fun _ i => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp i).1).1,
        back_pair h two inj a (mem_filter.mp i).2⟩
    apply (card_le_card inc).trans
    have cap := private_bound h (other (L x))
    rw [other_three a] at cap
    have := private_split L (L x)
    have := side_slots h two a
    omega
  have parts := links_join (G := A) (show Disjoint C B from sdiff_disjoint)
  have zero : mass A B = 0 := links_independent (DoubleSides.side_ind h.thin.tf D x)
  rw [show C ∪ B = D from sdiff_union_of_subset sub,zero] at parts
  change B.card ≤ 3 at few
  change 4*B.card + mass A D ≤ 24
  have upper := LowPairs.mass_bound h.thin.tf D
  rw [size] at upper
  by_contra! bad
  have lower : 2 ≤ B.card := by omega
  have cap := LowPairs.mass_bound h.thin.tf C
  have many : 5 ≤ links A C B := by
    rcases (show C.card = 3 ∨ C.card = 4 by omega) with k|k <;> rw [k] at cap <;> omega
  have := five_crossings h.thin.tf num few lower unique many
  omega

end Erdos151.MarkSums.End132
