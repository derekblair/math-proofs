import MathProofs.Erdos151.RamseyInside
import MathProofs.Erdos151.RamseyActiveFloors
import Mathlib.Tactic.Linarith

/-! Weighted triangle-free edge bound and the charge for one residual edge.
All sums in this file count both orientations. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums

abbrev Point := Fin 34
abbrev Label := Finset (Fin 6)

variable {A : SimpleGraph Point} {L : Point → Label}

def weighted (A : SimpleGraph Point) (w : Point → ℕ) :=
  ∑ x, ∑ y ∈ neighborsIn A univ x, w x * w y

theorem product_bound (a b : ℕ) : 4 * (a * b) ≤ (a+b)^2 := by
  rcases le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith

/-- Split at a neighborhood of largest total weight. -/
theorem weighted_bound (tf : TriangleFreeOn A univ) (w : Point → ℕ) :
    2 * weighted A w ≤ (∑ x, w x)^2 := by
  let f := fun x => ∑ y ∈ neighborsIn A univ x, w y
  obtain ⟨v,m,mx⟩ := exists_max_image univ f univ_nonempty
  let B := neighborsIn A univ v
  let C := univ \ B
  have ind : Independent A B := neighbors_independent tf m
  have small (x) (u : x ∈ B) : f x ≤ ∑ y ∈ C, w y := by
    apply sum_le_sum_of_subset
    intro y i
    exact mem_sdiff.mpr ⟨mem_univ _,fun j => ind u j (mem_neighbors.mp i).2⟩
  have b := sum_le_sum fun x u => Nat.mul_le_mul_left (w x) (small x u)
  have c := sum_le_sum (s := C) fun x _ => Nat.mul_le_mul_left (w x) (mx x (mem_univ x))
  rw [← sum_mul] at b c
  have both : (∑ x ∈ C, w x) + (∑ x ∈ B, w x) = ∑ x, w x :=
    sum_sdiff (subset_univ B)
  have split : (∑ x ∈ C, w x * f x) + (∑ x ∈ B, w x * f x) = weighted A w := by
    unfold weighted
    simp only [← mul_sum]
    exact sum_sdiff (f := fun x => w x * f x) (subset_univ B)
  have h := product_bound (∑ x ∈ C, w x) (∑ x ∈ B, w x)
  rw [both] at h
  change _ ≤ (∑ x ∈ C, w x) * (∑ x ∈ B, w x) at c
  rw [mul_comm (∑ x ∈ B, w x)] at b
  omega

def copies (i : ℕ) := Nat.choose (6-i) 2
def charge (i : ℕ) := i * (9-i) / 2
def zeroWt (i : ℕ) := if i = 0 then 1 else 0
def extra (i : ℕ) := i - 1

theorem edge_inequality : ∀ i ≤ 6, ∀ j ≤ 6, i+j ≤ 6 →
    copies (i+j) + charge i + charge j ≤ 14 + zeroWt i * zeroWt j + extra i * extra j := by
  decide +kernel

def edgeTotal (A : SimpleGraph Point) (L : Point → Label) :=
  ∑ x, ∑ y ∈ neighborsIn A univ x, copies (L x ∪ L y).card

def fees (A : SimpleGraph Point) (L : Point → Label) :=
  ∑ x, (neighborsIn A univ x).card * charge (L x).card

theorem charge_flip (A : SimpleGraph Point) (L : Point → Label) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, charge (L y).card) = fees A L := by
  unfold fees
  simp only [neighborsIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← smul_eq_mul,← sum_const,sum_filter]
  exact sum_congr rfl fun y _ => by rw [A.adj_comm]

theorem fourteen_mass (A : SimpleGraph Point) :
    (∑ x, (neighborsIn A univ x).card * 14) = 14 * mass A univ := by
  unfold mass
  rw [← sum_mul, mul_comm]

theorem edge_bound (h : Frozen.Rows A L) :
    edgeTotal A L + 2 * fees A L ≤ 14 * mass A univ +
      weighted A (fun x => zeroWt (L x).card) + weighted A (fun x => extra (L x).card) := by
  have each (x) (_ : x ∈ (univ : Finset Point)) (y) (u : y ∈ neighborsIn A univ x) :
      copies (L x ∪ L y).card + charge (L x).card + charge (L y).card ≤
        14 + zeroWt (L x).card * zeroWt (L y).card + extra (L x).card * extra (L y).card := by
    have sz : (L x ∪ L y).card ≤ 6 := by simpa using card_le_univ (L x ∪ L y)
    rw [card_union_of_disjoint (h.apart x y (mem_neighbors.mp u).2)] at sz ⊢
    exact edge_inequality _ (by omega) _ (by omega) sz
  have t := sum_le_sum fun x m => sum_le_sum (each x m)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at t
  rw [charge_flip,fourteen_mass] at t
  rw [two_mul,← add_assoc]
  exact t

end Erdos151.MarkSums
