import MathProofs.Erdos151.RamseySixReachCount
import MathProofs.Erdos151.RamseySixReachLabels

/-! Bounds for a triple neighborhood and the intersection of two
such neighborhoods in the six doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}

theorem Data.side_size (p : Data A L D) (a : (L x).card = 3) :
    (neighborsIn A D x).card ≤ 4 ∧
    (bill A L ≤ 34 → (neighborsIn A D x).card ≤ 3) := by
  let B := neighborsIn A D x
  have sub : B ⊆ D := filter_subset _ _
  have allB (v) (i : v ∈ B) : L v ⊆ other (L x) := near_triple p.rows (mem_neighbors.mp i).2
  have two (v) (i : v ∈ B) := p.two v (sub i)
  have slots := inside_slots p.rows allB (fun v i => (two v i).ge)
  rw [sum_congr rfl two,sum_const,smul_eq_mul,other_three a] at slots
  have rest := private_bound p.rows (L x)
  rw [a] at rest
  have := private_split L (L x)
  have := p.count
  change B.card ≤ 4 ∧ _
  exact ⟨by omega,fun low => (card_le_card (fits p.rows)).trans
    (p.three_pairs (p.distinct low) (other_three a))⟩

theorem Data.four_side (p : Data A L D) (a : (L x).card = 3)
    (four : (neighborsIn A D x).card = 4) : mass A D ≤ 12 := by
  let B := neighborsIn A D x
  have sub : B ⊆ D := filter_subset _ _
  have two : (D \ B).card = 2 := by rw [card_sdiff_of_subset sub,p.size,show B.card = 4 from four]
  have split := links_join (G := A) (show Disjoint (D \ B) B from sdiff_disjoint)
  have zero : mass A B = 0 := links_independent (side_ind p.rows.thin.tf D x)
  rw [sdiff_union_of_subset sub,zero] at split
  obtain ⟨u,v,ne,pair⟩ := card_eq_two.mp two
  by_cases e : A.Adj u v
  · have cap := LowPairs.mass_bound p.rows.thin.tf (D \ B)
    rw [two] at cap
    have cross := Eight128.adjacent p.rows.thin.tf e B
    rw [show B.card = 4 from four] at cross
    rw [pair,links,sum_pair ne] at split
    rw [pair] at cap
    omega
  have dx : (neighborsIn A univ x).card ≤ 5+1 := by have := p.rows.degree x; omega
  have bound := sum_le_sum (s := D \ B) fun z m =>
    side_common (i := 1) p.rows.thin p.low (p.out a) dx z (mem_sdiff.mp m).1
  rw [sum_const,smul_eq_mul,two] at bound
  change links A (D \ B) B ≤ 2 * (2+1) at bound
  have no : mass A (D \ B) = 0 := by rw [pair,nonedge_mass e]
  omega

theorem shared_delete (tf : TriangleFreeOn A univ) (size : D.card = 6) (x y : Point) :
    let B := neighborsIn A D x
    let C := neighborsIn A D y
    let c := (B ∩ C).card
    let z := (D \ (B ∪ C)).card
    (c = 1 → mass A D ≤ 12+2*z) ∧ (c = 2 → mass A D ≤ 8+4*z) := by
  intro B C c z
  have sub : B ∩ C ⊆ D := inter_subset_left.trans (filter_subset _ _)
  have inside (v) (m : v ∈ B ∩ C) : (neighborsIn A D v).card ≤ z := by
    apply card_le_card
    intro w i
    obtain ⟨d,e⟩ := mem_neighbors.mp i
    exact mem_sdiff.mpr ⟨d,fun t => (mem_union.mp t).elim
      (fun j => side_ind tf D x (mem_inter.mp m).1 j e)
      (fun j => side_ind tf D y (mem_inter.mp m).2 j e)⟩
  have total := sum_le_sum inside
  rw [sum_const,smul_eq_mul] at total
  have cap := LowPairs.mass_bound tf (D \ (B ∩ C))
  rw [card_sdiff_of_subset sub,size] at cap
  have part := links_join (G := A) (show Disjoint (D \ (B ∩ C)) (B ∩ C) from sdiff_disjoint)
  have zero : mass A (B ∩ C) = 0 := links_independent
    ((side_ind tf D x).subset inter_subset_left)
  rw [sdiff_union_of_subset sub,zero] at part
  have bound := links_mono (G := A) (U := B ∩ C) (show D \ (B ∩ C) ⊆ D from sdiff_subset)
  rw [links_flip A D] at bound
  change links A (B ∩ C) D ≤ (B ∩ C).card * z at total
  unfold c
  constructor <;> intro eq <;> rw [eq] at total cap <;> omega

end Erdos151.MarkSums.SixPairs
