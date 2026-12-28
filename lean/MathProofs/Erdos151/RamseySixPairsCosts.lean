import MathProofs.Erdos151.RamseySixPairsLabels

/-! At five blanks a repeated pair uses at least two units of blank load. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D B C Z : Finset Point}
  {x y z : Point} {K : Label}

def bill (A : SimpleGraph Point) (L : Point → Label) :=
  (∑ a, links A (blank L) (row L a)) + blankLoad A L

structure Data (A : SimpleGraph Point) (L : Point → Label) (D : Finset Point) : Prop where
  rows : Rows A L
  covers : CoversBlanks A L
  five : (blank L).card = 5
  count : (once L).card = 21
  size : D.card = 6
  two : ∀ v ∈ D, (L v).card = 2

theorem Data.low (p : Data A L D) (z) (i : z ∈ D) : (neighborsIn A univ z).card ≤ 7 := by
  have := p.rows.degree z
  rw [p.two z i] at this
  omega

theorem Data.out (p : Data A L D) (a : (L x).card = 3) : x ∉ D := by
  intro i
  have := p.two x i
  omega

theorem basic (h : Rows A L) (c : CoversBlanks A L) (t : (blank L).card = 5)
    (n : (once L).card = 21) : 33 + blankLoad A L ≤ bill A L := by
  have q := five_contacts h c t
  rw [← row_contacts,n] at q
  unfold bill
  omega

theorem Data.distinct (p : Data A L D) (cheap : bill A L ≤ 34) : Set.InjOn L ↑D := by
  intro u i v j same
  by_contra ne
  obtain ⟨a,b,d,eq⟩ := card_eq_two.mp (p.two u i)
  have pair := p.rows.repeated_pair d ne eq (same.symm.trans eq)
  have outside := private_bound p.rows (other (L u))
  have four : (other (L u)).card = 4 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,p.two u i]
  rw [four,eq] at outside
  have bound := private_split L (L u)
  rw [p.count,eq] at bound
  unfold privateSum at bound outside
  rw [sum_pair d] at bound
  have spent := sum_le_sum_of_subset
    (f := fun w => (neighborsIn A (blank L) w).card * extra (L w).card)
    (subset_univ ({u,v} : Finset Point))
  rw [sum_pair ne,← same,p.two u i,show extra 2 = 1 by rfl,mul_one,mul_one] at spent
  change _ ≤ blankLoad A L at spent
  have := basic p.rows p.covers p.five p.count
  have := p.five
  omega

end Erdos151.MarkSums.SixPairs
