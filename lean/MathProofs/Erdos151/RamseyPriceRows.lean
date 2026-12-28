import MathProofs.Erdos151.RamseyLocalPrices
import MathProofs.Erdos151.RamseyTripleNeighbors

/-! Lower bounds at the middle vertex of a directed contact.
Coverage here applies to every vertex, including private ones. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.LocalPrices
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

def degree (A : SimpleGraph Point) (x : Point) := (neighborsIn A univ x).card

def Covers (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ x, 6 - (L x).card ≤ ∑ y ∈ neighborsIn A univ x, (L y).card

set_option synthInstance.maxSize 2048 in
theorem covers (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) : Covers r.graph L := by
  intro x
  have sub : univ \ L x ⊆ (neighborsIn r.graph univ x).biUnion L := by
    intro a i
    obtain ⟨y,m,j⟩ := (conditions ok).2.2.2.1 x a (mem_sdiff.mp i).2
    exact mem_biUnion.mpr ⟨y,mem_neighbors.mpr ⟨mem_univ _,m⟩,j⟩
  have total := (card_le_card sub).trans card_biUnion_le
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at total
  exact total

theorem neighbor_deficit (h : Thin A univ 8) (m : mass A univ = 252) (x : Point) :
    need (degree A x) ≤ ∑ y ∈ neighborsIn A univ x, (8 - degree A y) := by
  have line : ∀ d ≤ 8, 5 ≤ d →
      2*need d + 252 ≤ 16*d + 2*DeepFloors.raised (33-d) := by decide +kernel
  have size : 33 - (neighborsIn A univ x).card = (dual A univ x).card := by
    have t := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin] at t
    omega
  have bound := line _ (h.deg (mem_univ x)) (min_five h x)
  rw [size] at bound
  have low := DeepFloors.raised_floor h (by simp) (mem_univ x)
  have split := h.mass_split (mem_univ x)
  have pay (y) (_ : y ∈ neighborsIn A univ x) :
      8 ≤ (8 - degree A y) + degree A y := by omega
  have total := sum_le_sum pay
  rw [sum_const,smul_eq_mul,sum_add_distrib] at total
  unfold rowsum at split
  unfold degree at total ⊢
  omega

def bill (A : SimpleGraph Point) (L : Point → Label) (x y : Point) :=
  demand (L x).card (degree A x) (L y).card (degree A y)

def credit (A : SimpleGraph Point) (L : Point → Label) (x y : Point) :=
  allowance (L x).card (degree A x) (L y).card

theorem price_row (h : Rows A L) (m : mass A univ = 252) (c : Covers A L) (x : Point) :
    (∑ y ∈ neighborsIn A univ x, credit A L x y) + 287*degree A x +
        312*(if x ∈ once L then 1 else 0) ≤
      (∑ y ∈ neighborsIn A univ x, bill A L x y) + 172*gain (L x).card (degree A x) +
        1927 + 69*zeroWt (L x).card + 369*(L x).card := by
  let p := prices (L x).card (degree A x)
  have few : (∑ y ∈ neighborsIn A univ x, zeroWt (L y).card) ≤ 3 := by
    have eq : (neighborsIn A univ x).filter (fun y => (L y).card = 0) =
        neighborsIn A (blank L) x := by
      ext y
      simp only [mem_filter,mem_neighbors,blank,mem_univ,true_and,and_comm]
    unfold zeroWt
    rw [← card_filter,eq]
    exact h.blanks.cap _ (filter_subset _ _) ((neighbors_independent h.thin.tf (mem_univ x)).subset
      (filter_subset_filter _ (subset_univ _)))
  have a := Nat.mul_le_mul_left p.blanks few
  have b := Nat.mul_le_mul_left p.deficit (neighbor_deficit h.thin m x)
  have e := Nat.mul_le_mul_left p.marks (c x)
  have lo : 5 ≤ degree A x := min_five h.thin x
  have hi : degree A x + (L x).card ≤ 9 := h.degree x
  have t := vertex_table (L x).card (by omega) (degree A x) (h.thin.deg (mem_univ x)) lo hi
  simp only [credit,allowance,bill,demand,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,
    mem_once]
  unfold p at a b e
  simp only [degree] at a b e t ⊢
  omega

end Erdos151.MarkSums.LocalPrices
