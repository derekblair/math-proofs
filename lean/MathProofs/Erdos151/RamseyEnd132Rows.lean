import MathProofs.Erdos151.RamseyEnd132
import MathProofs.Erdos151.RamseyFullPartners
import MathProofs.Erdos151.RamseyFiveContacts

/-! Count the edges between a six-row and each other row. Members
of both rows contribute none. An omitted bonus is possible only
if an eight-row misses the six-row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.End132
open Frozen TripleBlocks

structure Data (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  long : ∀ a, 6 ≤ (row L a).card
  paid : ∀ z, (neighborsIn A univ z).card + max 1 (L z).card = 9
  floors : PairFloors A L
  massEq : mass A univ = 264
  blanks : (blank L).card = 3
  singles : (once L).card = 23
  marks : (∑ z, (L z).card) = 39

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}

theorem Data.small (d : Data A L) (z) : (L z).card ≤ 2 := by
  have := label_limit L z
  rw [d.marks,d.blanks,d.singles] at this
  omega

theorem Data.partition (d : Data A L) : univ = blank L ∪ twice L ∪ once L := by
  ext z
  have := d.small z
  simp only [mem_union,mem_once,blank,twice,mem_filter,mem_univ,true_and,true_iff]
  omega

theorem Data.eight (d : Data A L) : (twice L).card = 8 := by
  have t := congrArg card d.partition
  rw [card_union_of_disjoint (parts L).2,card_union_of_disjoint (parts L).1,
    d.blanks,d.singles,card_univ,Fintype.card_fin] at t
  omega

theorem Data.join (d : Data A L) (i : Fin 6) :
    group L i ∪ through L i = row L i ∧ Disjoint (group L i) (through L i) := by
  have toRow (z) (m : z ∈ group L i) : i ∈ L z := by rw [(mem_filter.mp m).2]; simp
  constructor
  · ext z
    refine ⟨fun m => mem_filter.mpr ⟨mem_univ _,(mem_union.mp m).elim (toRow z)
      (fun h => (mem_filter.mp h).2)⟩,fun m => ?_⟩
    have j : i ∈ L z := (mem_filter.mp m).2
    have sub := singleton_subset_iff.mpr j
    by_cases pair : (L z).card = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pair⟩,j⟩)
    have := d.small z
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
      (eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)).symm⟩)
  apply disjoint_left.mpr
  intro z i j
  have k := (mem_filter.mp (mem_filter.mp j).1).2
  rw [(mem_filter.mp i).2,card_singleton] at k
  omega

theorem Data.size (d : Data A L) (i : Fin 6) :
    (row L i).card = (group L i).card + (through L i).card := by
  rw [← (d.join i).1,card_union_of_disjoint (d.join i).2]

theorem Data.inj (d : Data A L) : Set.InjOn L ↑(twice L) := by
  intro x i y j same
  by_contra ne
  exact distinct_pairs d.rows d.singles.ge i j ne same

def missed (L : Point → Label) :=
  (tall L).biUnion fun i => univ \ (row L i).biUnion L

theorem Data.bonus (d : Data A L) (ne : b ≠ a) (six : (row L a).card = 6)
    (good : a ∉ missed L) : 1 ≤ pairBonus L {b,a} := by
  by_contra! low
  have m : ({b,a} : Label) ∈ pairs :=
    mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩
  rcases bad_pair d.rows d.floors d.long m (by omega) with both|⟨i,t,j,u,eq⟩
  · have := (mem_filter.mp ((mem_powersetCard.mp both).1 (show a ∈ ({b,a} : Label) by simp))).2
    omega
  have hit : a ∈ ({i,j} : Label) := by rw [← eq]; simp
  rcases mem_insert.mp hit with rfl|r
  · have := (mem_filter.mp t).2
    omega
  exact good (mem_biUnion.mpr ⟨i,t,by rw [mem_singleton.mp r]; exact u⟩)

private theorem row_mass (h : Rows A L) (a b : Fin 6) :
    mass A (row L b ∪ row L a) ≤ 2*links A (row L a) (row L b) := by
  let R := row L b \ row L a
  have sub : R ⊆ row L b := sdiff_subset
  have cross := links_mono (G := A) (U := row L a) sub
  rw [links_flip A (row L b)] at cross
  have eq : R ∪ row L a = row L b ∪ row L a := by
    ext z
    simp only [R,mem_union,mem_sdiff]
    tauto
  have zero : mass A R = 0 := links_independent ((h.row_ind b).subset sub)
  have none : mass A (row L a) = 0 := links_independent (h.row_ind a)
  rw [← eq,links_join (show Disjoint R (row L a) from sdiff_disjoint),zero,none]
  omega

set_option maxHeartbeats 600000 in
theorem Data.minimum (d : Data A L) (six : (row L a).card = 6)
    (good : a ∉ missed L) (ne : b ≠ a) : 12 ≤ links A (row L a) (row L b) := by
  let U := row L b ∪ row L a
  have paid (z) (m : z ∈ U) : (neighborsIn A univ z).card + (L z).card = 9 := by
    have pos : (L z).Nonempty := (mem_union.mp m).elim
      (fun i => ⟨b,(mem_filter.mp i).2⟩) (fun i => ⟨a,(mem_filter.mp i).2⟩)
    have := card_pos.mpr pos
    have := d.paid z
    omega
  have total := sum_congr rfl paid
  rw [sum_add_distrib,sum_const,smul_eq_mul] at total
  change links A U univ + _ = _ at total
  have count := sum_sdiff (f := fun z => (L z).card) (subset_univ U)
  rw [d.marks] at count
  have dis : Disjoint (univ \ U) U := sdiff_disjoint
  have cut := links_join (G := A) dis
  have deg := links_split (G := A) (U := U) dis
  rw [sdiff_union_of_subset (subset_univ U),d.massEq] at cut
  rw [sdiff_union_of_subset (subset_univ U),links_flip A U (univ \ U),links_self] at deg
  have cap : mass A U ≤ 2*links A (row L a) (row L b) := row_mass d.rows a b
  have gain := d.bonus ne six good
  have loss : pairLoss L {b,a} = 0 := by
    have no : ¬ ({b,a} : Label) ⊆ tall L := by
      intro sub
      have := (mem_filter.mp (sub (by simp : a ∈ ({b,a} : Label)))).2
      omega
    simp [pairLoss,no]
  have floor := (d.floors {b,a}
    (mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)).2
  rw [loss,restoredOrder,row_complement,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at floor
  unfold U at total count cut deg cap
  omega

end Erdos151.MarkSums.End132
