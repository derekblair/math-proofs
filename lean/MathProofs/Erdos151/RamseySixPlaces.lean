import MathProofs.Erdos151.RamseySixContacts
import MathProofs.Erdos151.RamseyEightLedger

/-! Count the blanks with a place left after their blank and private
neighbors. A blank missing every group of three has two such places,
since all the marks used by those neighbors lie in the three full groups. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {z : Point} {a : Fin 6}

def used (A : SimpleGraph Point) (L : Point → Label) (z : Point) :=
  (neighborsIn A (blank L) z).card + (neighborsIn A (once L) z).card

def freeBlanks (A : SimpleGraph Point) (L : Point → Label) :=
  (blank L).filter fun z => used A L z ≤ 7

def smallMarks (L : Point → Label) : Label := univ.filter fun i => (group L i).card = 3

def cost (A : SimpleGraph Point) (L : Point → Label) (i : Fin 6) :=
  links A (blank L) (group L i)

theorem three_small (p : SixBudget A L) : (smallMarks L).card = 3 := by
  have line (i : Fin 6) (_ : i ∈ univ) :
      (group L i).card + (if (group L i).card = 3 then 1 else 0) = 4 := by
    have := p.low i
    have := p.private_cap i
    split <;> omega
  have total := sum_congr rfl line
  rw [sum_add_distrib,← Frozen.private_total,p.count,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at total
  unfold smallMarks
  omega

theorem used_eq (A : SimpleGraph Point) (L : Point → Label) (z : Point) :
    (neighborsIn A (blank L ∪ once L) z).card = used A L z := by
  have sep : Disjoint (blank L) (once L) := (disjoint_union_left.mp (Frozen.parts L).2).1
  simpa only [links,sum_singleton,used] using links_split (G := A) (U := {z}) sep

theorem missing_free (p : SixBudget A L) (m : z ∈ blank L)
    (miss : (neighborsIn A (group L a) z).card = 0) : z ∈ freeBlanks A L := by
  have := card_pos.mpr (p.covers a z m)
  have room := p.row_budget_on a {z}
  simp only [links,sum_singleton,card_singleton] at room
  have eq := private_sum A L z
  rw [← add_sum_erase _ _ (mem_univ a)] at eq
  exact mem_filter.mpr ⟨m,by unfold used; omega⟩

theorem positive_free (p : SixBudget A L) (m : z ∈ blank L) {y : Point}
    (big : 2 ≤ (L y).card) (edge : A.Adj z y) : z ∈ freeBlanks A L := by
  let N := neighborsIn A (blank L ∪ once L) z
  have out : y ∉ N := by
    intro i
    rcases mem_union.mp (mem_neighbors.mp i).1 with b|u
    · have zero : (L y).card = 0 := (mem_filter.mp b).2
      omega
    have := mem_once.mp u
    omega
  have sub : insert y N ⊆ neighborsIn A univ z :=
    insert_subset (mem_neighbors.mpr ⟨mem_univ _,edge⟩) (filter_subset_filter _ (subset_univ _))
  have cap := (card_le_card sub).trans (p.thin.deg (mem_univ z))
  rw [card_insert_of_notMem out,show N.card = used A L z from used_eq A L z] at cap
  exact mem_filter.mpr ⟨m,by omega⟩

theorem miss_all (p : SixBudget A L)
    (miss : ∀ i ∈ smallMarks L, (neighborsIn A (group L i) z).card = 0) :
    used A L z ≤ 6 := by
  let N := neighborsIn A (blank L ∪ once L) z
  have sub : N.biUnion L ⊆ univ \ smallMarks L := by
    intro i j
    obtain ⟨y,n,u⟩ := mem_biUnion.mp j
    obtain ⟨b,e⟩ := mem_neighbors.mp n
    have pos := card_pos.mpr (show (L y).Nonempty from ⟨i,u⟩)
    refine mem_sdiff.mpr ⟨mem_univ _,fun v => ?_⟩
    rcases mem_union.mp b with f|s
    · have zero : (L y).card = 0 := (mem_filter.mp f).2
      omega
    have eq : {i} = L y := eq_of_subset_of_card_le (singleton_subset_iff.mpr u)
      (by rw [card_singleton,mem_once.mp s])
    have := card_pos.mpr (show (neighborsIn A (group L i) z).Nonempty from
      ⟨y,mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq.symm⟩,e⟩⟩)
    have := miss i v
    omega
  have cap := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,three_small p] at cap
  have ind : Independent A N := (neighbors_independent p.thin.tf (mem_univ z)).subset
    (filter_subset_filter _ (subset_univ _))
  have := p.marks N ind
  rw [← used_eq]
  change N.card ≤ 6
  omega

end Erdos151.MarkSums.SixBlanks
