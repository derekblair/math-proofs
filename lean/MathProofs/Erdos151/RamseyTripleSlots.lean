import MathProofs.Erdos151.RamseyMarkSlots
import MathProofs.Erdos151.RamseyTripleBound

/-! Adjacent triples charge complementary rows. With three doubles
and twelve incidences from the triples this forces a matching. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleWalks
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {U T : Finset Point}

theorem triple_slots (h : Rows A L) (sub : T ⊆ U)
    (shape : ∀ y ∈ U, extra (L y).card = 1 + if y ∈ T then 1 else 0)
    {x : Point} (three : (L x).card = 3) :
    2*(neighborsIn A U x).card + (neighborsIn A T x).card +
      privateSum L (other (L x)) ≤ 18 := by
  have many (y) (i : y ∈ U) : 2 ≤ (L y).card := by
    have eq := shape y i
    unfold extra at eq
    omega
  have cap := neighbor_slots h x many
  dsimp only at cap
  rw [other_three three,load_eq (w := fun y => extra (L y).card) A sub shape] at cap
  omega

theorem slot_cap (h : Rows A L) (sub : T ⊆ U)
    (shape : ∀ y ∈ U, extra (L y).card = 1 + if y ∈ T then 1 else 0)
    (three : ∀ x ∈ T, (L x).card = 3)
    (count : 2*(U \ T).card + (once L).card = 28) :
    ∀ x ∈ T, (neighborsIn A U x).card ≤ (U \ T).card := by
  intro x i
  have cap := triple_slots h sub shape (three x i)
  have part := private_split L (L x)
  have bound := private_bound h (L x)
  rw [three x i] at bound
  have split := links_split (G := A) (U := {x}) (show Disjoint (U \ T) T from sdiff_disjoint)
  rw [sdiff_union_of_subset sub] at split
  simp only [links,sum_singleton] at split
  have few : (neighborsIn A (U \ T) x).card ≤ (U \ T).card := card_le_card (filter_subset _ _)
  omega

theorem saturated_slots (h : Rows A L) (sub : T ⊆ U)
    (shape : ∀ y ∈ U, extra (L y).card = 1 + if y ∈ T then 1 else 0)
    (three : ∀ x ∈ T, (L x).card = 3) (four : T.card = 4)
    (doubles : (U \ T).card = 3) (p : (once L).card = 22)
    (full : 12 ≤ links A T U) : mass A T ≤ 4 := by
  have le (x) (i : x ∈ T) : (neighborsIn A U x).card ≤ 3 :=
    (slot_cap h sub shape three (by omega) x i).trans doubles.le
  have eq (x) (i : x ∈ T) : (neighborsIn A U x).card = 3 := by
    by_contra ne
    have strict := sum_lt_sum le ⟨x,i,lt_of_le_of_ne (le x i) ne⟩
    rw [sum_const,smul_eq_mul,four] at strict
    unfold links at full
    omega
  have one (x) (i : x ∈ T) : (neighborsIn A T x).card ≤ 1 := by
    by_contra! many
    obtain ⟨y,j⟩ := card_pos.mp (show 0 < (neighborsIn A T x).card by omega)
    obtain ⟨k,e⟩ := mem_neighbors.mp j
    have pos := card_pos.mpr (show (neighborsIn A T y).Nonempty from
      ⟨x,mem_neighbors.mpr ⟨i,e.symm⟩⟩)
    have complement : L y = other (L x) := by
      apply eq_of_subset_of_card_le
      · exact fun _ b => mem_other.mpr fun a => disjoint_left.mp (h.apart _ _ e) a b
      exact (other_three (three x i)).le.trans (three y k).ge
    have left := triple_slots h sub shape (three x i)
    have right := triple_slots h sub shape (three y k)
    rw [eq x i] at left
    rw [eq y k,complement,other_other] at right
    have := private_split L (L x)
    omega
  have bound := sum_le_sum one
  rw [sum_const,smul_eq_mul,four] at bound
  exact bound

end Erdos151.MarkSums.TripleWalks
