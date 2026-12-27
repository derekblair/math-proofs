import MathProofs.Erdos151.RamseySevenLimit

/-! On eight blanks the four vertices of internal degree two have
disjoint neighborhoods. They induce a matching. A group of two
missing five blanks must meet at least two of these four vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Finset Point}

private theorem five_degree {S : Finset Point} {x : Point} (h : Thin A S 2)
    (five : S.card = 5) (i : x ∈ S) : 2 ≤ (neighborsIn A S x).card := by
  have small := (edge_bounds 1 (by decide) (h.away i)).1
  change (dual A S x).card < 3 at small
  have := dual_size (G := A) i
  omega

theorem one_low (h : Rows A L) (eight : (blank L).card = 8)
    (sub : X ⊆ blank L) (four : X.card = 4)
    (lo : ∀ x ∈ X, (neighborsIn A (blank L) x).card = 2) :
    ∀ x ∈ blank L, (neighborsIn A X x).card = 1 := by
  have bound (z) (i : z ∈ blank L) : (neighborsIn A X z).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y u v
    obtain ⟨a,e⟩ := mem_neighbors.mp u
    obtain ⟨b,f⟩ := mem_neighbors.mp v
    by_contra ne
    have m : y ∈ dual A (blank L) x :=
      mem_dual.mpr ⟨sub b,ne.symm,h.blanks.tf i (sub a) (sub b) e f⟩
    have size := dual_size (G := A) (sub a)
    rw [lo x a,eight] at size
    have deg := five_degree (h.blanks.away (sub a)) (by omega) m
    have eq : neighborsIn A (dual A (blank L) x) y = neighborsIn A (blank L) y :=
      eq_of_subset_of_card_le (filter_subset_filter _ sdiff_subset) (by rw [lo y b]; exact deg)
    have hit : z ∈ neighborsIn A (blank L) y := mem_neighbors.mpr ⟨i,f.symm⟩
    rw [← eq] at hit
    exact (mem_dual.mp (mem_neighbors.mp hit).1).2.2 e.symm
  have total : links A (blank L) X = 8 := by
    rw [links_flip,links,sum_congr rfl lo,sum_const,smul_eq_mul,four]
  intro x i
  by_contra ne
  have strict := sum_lt_sum bound ⟨x,i,lt_of_le_of_ne (bound x i) ne⟩
  rw [sum_const,smul_eq_mul,mul_one,eight] at strict
  unfold links at total
  omega

theorem low_matching (h : Rows A L) (eight : (blank L).card = 8)
    (sub : X ⊆ blank L) (four : X.card = 4)
    (lo : ∀ x ∈ X, (neighborsIn A (blank L) x).card = 2) :
    ∀ x ∈ X, (neighborsIn A X x).card = 1 :=
  fun x i => one_low h eight sub four lo x (sub i)

private def missed (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) :=
  (blank L).filter fun x => (neighborsIn A (group L a) x).card = 0

private theorem missed_size {S : Finset Point} (sub : S ⊆ blank L) (A : SimpleGraph Point)
    (a : Fin 6) : S.card ≤ (S ∩ missed A L a).card + links A S (group L a) := by
  have line (x) (i : x ∈ S) : 1 ≤ (if x ∈ missed A L a then 1 else 0) +
      (neighborsIn A (group L a) x).card := by
    by_cases zero : (neighborsIn A (group L a) x).card = 0
    · rw [if_pos (show x ∈ missed A L a from mem_filter.mpr ⟨sub i,zero⟩)]
      omega
    omega
  have := sum_le_sum line
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← card_filter,filter_mem_eq_inter] at this
  exact this

/-- An independent subset of the missed blanks extends by both
private vertices. If five blanks are missed, each has two neighbors
among the five and exactly one low neighbor in the whole blank set. -/
private theorem missed_pair (h : Rows A L) (eight : (blank L).card = 8)
    (sub : X ⊆ blank L) (four : X.card = 4)
    (lo : ∀ x ∈ X, (neighborsIn A (blank L) x).card = 2)
    {a : Fin 6} (two : (group L a).card = 2) :
    (missed A L a).card ≤ 4 ∨
      ((missed A L a).card = 5 ∧ (X ∩ missed A L a).card ≤ 2) := by
  let D := missed A L a
  have inc : D ⊆ blank L := filter_subset _ _
  have cap : Thin A D 2 := by
    refine ⟨(h.blanks.restrict inc).tf,?_⟩
    intro I s ind
    have b := s.trans inc
    obtain ⟨small,g⟩ := h.private_part a
    have both : Independent A (I ∪ group L a) := by
      apply ind.combine g
      intro x i z j e
      have zero : (neighborsIn A (group L a) x).card = 0 := (mem_filter.mp (s i)).2
      have := card_pos.mpr (show (neighborsIn A (group L a) x).Nonempty from
        ⟨z,mem_neighbors.mpr ⟨j,e⟩⟩)
      omega
    have := small.cap _ (union_subset_union b (Subset.refl _)) both
    rw [card_union_of_disjoint ((blank_disjoint L a).mono_left b),two] at this
    omega
  by_cases few : D.card ≤ 4
  · exact .inl few
  have size := (edge_bounds 2 (by decide) cap).1
  change D.card < 6 at size
  have five : D.card = 5 := by omega
  have lower := sum_le_sum (s := X ∩ D) fun _ i => five_degree cap five (mem_inter.mp i).2
  rw [sum_const,smul_eq_mul] at lower
  change (X ∩ D).card * 2 ≤ links A (X ∩ D) D at lower
  have upper : links A (X ∩ D) D ≤ links A X D := links_mono inter_subset_left
  have count : links A D X = 5 := by
    rw [links,sum_congr rfl (fun x i => one_low h eight sub four lo x (inc i)),
      sum_const,smul_eq_mul,mul_one,five]
  rw [links_flip A X D,count] at upper
  exact .inr ⟨five,show (X ∩ D).card ≤ 2 by omega⟩

theorem few_small (h : Rows A L) (eight : (blank L).card = 8)
    (sub : X ⊆ blank L) (four : X.card = 4)
    (lo : ∀ x ∈ X, (neighborsIn A (blank L) x).card = 2)
    {a : Fin 6} (two : (group L a).card = 2) :
    8 ≤ 2 * links A (blank L) (group L a) + links A X (group L a) := by
  have cost := missed_size (Subset.refl (blank L)) A a
  rw [inter_eq_right.mpr (show missed A L a ⊆ blank L from filter_subset _ _)] at cost
  have := missed_size sub A a
  have := missed_pair h eight sub four lo two
  omega

theorem small_hits (h : Rows A L) (eight : (blank L).card = 8)
    (sub : X ⊆ blank L) (four : X.card = 4)
    (lo : ∀ x ∈ X, (neighborsIn A (blank L) x).card = 2)
    {a : Fin 6} (two : (group L a).card = 2) (zero : links A X (group L a) = 0) :
    ∀ y ∈ blank L \ X, 1 ≤ (neighborsIn A (group L a) y).card := by
  intro y i
  obtain ⟨m,out⟩ := mem_sdiff.mp i
  by_contra! none
  have covered : X ⊆ missed A L a := by
    intro x j
    have := single_le_sum (f := fun w => (neighborsIn A (group L a) w).card)
      (fun _ _ => Nat.zero_le _) j
    unfold links at zero
    exact mem_filter.mpr ⟨sub j,by omega⟩
  have hit : y ∈ missed A L a := mem_filter.mpr ⟨m,by omega⟩
  have size := card_le_card (insert_subset hit covered)
  rw [card_insert_of_notMem out] at size
  have bound := missed_pair h eight sub four lo two
  rw [inter_eq_left.mpr covered] at bound
  omega

end Erdos151.MarkSums.EightBlanks
