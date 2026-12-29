import MathProofs.Erdos151.RamseyPrice95Contacts
import MathProofs.Erdos151.RamseySixEquality
import MathProofs.Erdos151.RamseyDoubleSides

/-! Count neighbor weights on the positive support once. The two
excess incidences require one further count on a pair of triples
or two on a single vertex with four marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Price95
open Frozen WalkDeficit Loss129 TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

set_option maxHeartbeats 600000 in
private theorem reverse_cost : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    ∀ n ≤ 8, 1 ≤ n → (d = 5 → i = 3 → 2 ≤ n) →
    n * extra i + d*(8-d) + 6*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) + 5*d ≤
      n*(8-d) + 2*gain i d + 2*extra i + 52 := by decide +kernel

theorem support (h : Rows A L) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)
    (w : (∑ x, extra (L x).card) = 11)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 70)
    (size : (positives L).card = 9) :
    (∑ x ∈ positives L, ∑ y ∈ neighborsIn A univ x, extra (L y).card) ≤
      20 + 2*gains A L := by
  have each (x : Point) (i : x ∈ univ) :
      (neighborsIn A (positives L) x).card * extra (L x).card +
        (neighborsIn A univ x).card * loss A x +
        6*((L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0)) +
        5*(neighborsIn A univ x).card ≤
      (neighborsIn A (positives L) x).card * loss A x +
        2*gain (L x).card (neighborsIn A univ x).card + 2*extra (L x).card + 52 := by
    obtain ⟨one,two⟩ := contacts h m low w x
    have lo := min_five h.thin x
    have cap := h.degree x
    have hi := (card_le_card (filter_subset_filter _ (subset_univ (positives L)) :
      neighborsIn A (positives L) x ⊆ neighborsIn A univ x)).trans (h.thin.deg i)
    simp only [mem_once]
    exact reverse_cost _ (by omega) _ (h.thin.deg i) lo cap _ hi one two
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have outside := sum_le_sum (s := univ \ positives L) fun x _ => low x
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,size] at outside
  have split := sum_sdiff (f := fun x => ∑ y ∈ neighborsIn A univ x, loss A y)
    (subset_univ (positives L))
  rw [TripleWalks.by_middle A univ (positives L), TripleWalks.by_middle A univ univ] at split
  rw [TripleWalks.by_middle]
  unfold mass at m
  unfold gains
  omega

private theorem pair (h : Rows A L) (size : (positives L).card = 9)
    (two : (triples L).card = 2) :
    links A (triples L) (positives L) + mass A (triples L) ≤ 11 := by
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  have da : (neighborsIn A univ a).card ≤ 6 := by
    have := mem_triple.mp (show a ∈ triples L by rw [eq]; simp)
    have := h.degree a
    omega
  have db : (neighborsIn A univ b).card ≤ 6 := by
    have := mem_triple.mp (show b ∈ triples L by rw [eq]; simp)
    have := h.degree b
    omega
  let U := neighborsIn A (positives L) a
  let V := neighborsIn A (positives L) b
  have both : U ∪ V ⊆ positives L :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card both
  rw [show links A (triples L) (positives L) = U.card + V.card by
    rw [eq,links,sum_pair ne]]
  by_cases e : A.Adj a b
  · have dis : Disjoint U V :=
      disjoint_left.mpr fun z i j => h.thin.tf (mem_univ a) (mem_univ b) (mem_univ z)
        e (mem_neighbors.mp i).2 (mem_neighbors.mp j).2
    have union := card_union_of_disjoint dis
    have cap := LowPairs.mass_bound h.thin.tf (triples L)
    rw [two] at cap
    omega
  have sub : U ∩ V ⊆ label A univ a b :=
    fun _ i => mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp i).1).2,
      (mem_neighbors.mp (mem_inter.mp i).2).2⟩
  have zero : mass A (triples L) = 0 := by rw [eq,DoubleSides.nonedge_mass e]
  have := LowPairs.common h.thin ne da db (by decide)
  have := card_le_card sub
  have := card_union_add_card_inter U V
  omega

theorem upper (h : Rows A L) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 5) (p : (once L).card = 20) :
    weighted A (fun x => extra (L x).card) ≤ 31 + 2*gains A L := by
  have w : (∑ x, extra (L x).card) = 11 := by rw [extra_weight,s,t]
  have size : (positives L).card = 9 := by rw [positives,LowPairs.extra_support,t,p]
  have := support h m low w (by omega) size
  have := weighted_split h
  have := SixBlanks.count_large h
  by_cases none : (triples L).card = 0
  · have eq := card_eq_zero.mp none
    have first : links A (triples L) (positives L) = 0 := by rw [eq,links,sum_empty]
    have second : mass A (triples L) = 0 := by rw [eq,mass,sum_empty]
    omega
  have := pair h size (by omega)
  omega

end Erdos151.MarkSums.Price95
