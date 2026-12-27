import MathProofs.Erdos151.RamseyFiveTripleSides
import MathProofs.Erdos151.RamseyShortWeight

/-! With two doubles and five triples, ordered weight above 42
requires a triple with two triple neighbors. This costs at least
three contacts from blanks to triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label} {T D : Finset Point}

private theorem cross_limit (tf : TriangleFreeOn A univ) (five : T.card = 5)
    (edge : ∀ x ∈ T, ∀ y ∈ T, A.Adj x y →
      (neighborsIn A T x).card + (neighborsIn A T y).card ≤ 3) :
    (D.card = 1 → 4*(mass A T + links A T D) + mass A D ≤ 36) ∧
    (D.card = 2 → 4*(mass A T + links A T D) + mass A D ≤ 48) := by
  obtain ⟨six,cap⟩ := five_edges tf five edge
  have crossing (v : ℕ) (b : ∀ z, (neighborsIn A T z).card ≤ v) :
      links A T D ≤ D.card * v := by
    rw [links_flip]
    simpa only [links,sum_const,smul_eq_mul] using sum_le_sum (s := D) fun z _ => b z
  have upper := LowPairs.mass_bound tf D
  obtain ⟨_,even⟩ := mass_even A T
  constructor
  · intro one
    rw [one] at upper
    have total := sum_le_sum (s := D) fun z _ => cap z
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,one] at total
    rw [links_flip A T D]
    unfold links
    omega
  intro two
  rw [two] at upper
  by_cases hit : mass A D = 0
  · by_cases high : mass A T = 6
    · have := crossing 3 (fun z => by have := cap z; omega)
      omega
    by_cases mid : mass A T = 4
    · have := crossing 4 (fun z => by have := cap z; omega)
      omega
    have := crossing 5 (fun z => by have := cap z; omega)
    omega
  have := adjacent_doubles tf two hit T
  omega

theorem five_weight (h : Rows A L) (small : ∀ x, (L x).card ≤ 3)
    (s : (∑ x, (L x).card) = 40)
    (counts : ((blank L).card = 5 ∧ (once L).card = 23) ∨
      ((blank L).card = 6 ∧ (once L).card = 21)) :
    let w := weighted A (fun x => extra (L x).card)
    ((blank L).card = 5 → w ≤ 36) ∧
      ((blank L).card = 6 → w ≤ 48 ∧ (blankLoad A L < 6 → w ≤ 42)) := by
  let U := supportOf fun x => extra (L x).card
  let T := triples L
  let D := U \ T
  have many : 16 ≤ (once L).card := by omega
  have sum : 2*(blank L).card + (once L).card = 33 := by omega
  have few := few_contacts h counts
  have sub : T ⊆ U := fun x i =>
    mem_filter.mpr ⟨mem_univ _,by simp [mem_triple.mp i,extra]⟩
  have shape (x) (i : x ∈ U) :
      extra (L x).card = 1 + if x ∈ T then 1 else 0 := by
    have low : 0 < (L x).card - 1 := (mem_filter.mp i).2
    have := small x
    simp only [T,extra,mem_triple]
    split <;> omega
  have five : T.card = 5 := by unfold T; have := count_triples small; omega
  have rest : D.card + 4 = (blank L).card := by
    have size : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
    unfold D
    have := card_sdiff_add_card_eq_card sub
    omega
  have edge (x) (i : x ∈ T) (y) (j : y ∈ T) (e : A.Adj x y) :=
    edge_degrees h many (by omega) i j e
  obtain ⟨one,two⟩ := cross_limit (D := D) h.thin.tf five edge
  have part := links_split (G := A) (U := T) (show Disjoint (U \ T) T from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_self,add_comm] at part
  have split := split_weight A sub shape
  rw [Heavy.restrict_total,part] at split
  refine ⟨fun t => split.le.trans (one (by omega)),fun t =>
    ⟨split.le.trans (two (by omega)),?_⟩⟩
  intro light
  have deg (x) (i : x ∈ T) : (neighborsIn A T x).card ≤ 1 := by
    by_contra! large
    obtain ⟨y,j⟩ := card_pos.mp (show 0 < (neighborsIn A T x).card by omega)
    have := card_pos.mpr (show (neighborsIn A T y).Nonempty from
      ⟨x,mem_neighbors.mpr ⟨i,(mem_neighbors.mp j).2.symm⟩⟩)
    have := edge_charge h many i (mem_neighbors.mp j).1 (mem_neighbors.mp j).2
    have := triple_load A L
    omega
  have bound (z : Point) (_ : z ∈ D) : 2*(neighborsIn A T z).card + mass A T ≤ 10 := by
    have := missed_ends h.thin.tf deg z
    have := card_le_card (show neighborsIn A T z ⊆ T from filter_subset _ _)
    omega
  have total := sum_le_sum bound
  have sz : D.card = 2 := by omega
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,sz] at total
  have cap := LowPairs.mass_bound h.thin.tf D
  rw [sz] at cap
  change 2 * links A D T + 2 * mass A T ≤ 2 * 10 at total
  rw [links_flip] at total
  omega

end Erdos151.MarkSums.TripleBlocks
