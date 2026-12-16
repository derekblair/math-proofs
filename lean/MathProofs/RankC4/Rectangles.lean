import MathProofs.RankC4.Scores
import Mathlib.Tactic.Tauto

/-! Count unoriented copies by their two opposite pairs. The sets of tuples
are specifications only. The algorithm never enumerates them. -/
noncomputable section
namespace RankC4
open Finset
open scoped Classical

variable {X Y : Type}

abbrev Box (X Y : Type) := (X × X) × (Y × Y)

def Valid (A : Adj X Y) (q : Box X Y) : Prop :=
  q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
  q.2.1 ∈ A q.1.1 ∧ q.2.1 ∈ A q.1.2 ∧ q.2.2 ∈ A q.1.1 ∧ q.2.2 ∈ A q.1.2

/-- Select one member of each orbit of an involution by comparing keys. -/
lemma halve {T I : Type} [LinearOrder I] (s : Finset T) (e : T → T) (f : T → I)
    (inv : Function.Involutive e) (closed : ∀ x ∈ s, e x ∈ s)
    (apart : ∀ x ∈ s, f x ≠ f (e x)) :
    s.card = 2 * (s.filter fun x => f x < f (e x)).card := by
  let p := fun x => f x < f (e x)
  have h : (s.filter p).card = (s.filter fun x => ¬ p x).card := by
    refine card_bij' (fun x _ => e x) (fun x _ => e x) ?_ ?_
      (fun x _ => inv x) (fun x _ => inv x)
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨closed x hx, by simpa [p, inv x] using h.le⟩
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨closed x hx, by
        simpa [p, inv x] using lt_of_le_of_ne (le_of_not_gt h) (apart x hx).symm⟩
  rw [two_mul, ← card_filter_add_card_filter_not (s := s) p, ← h]

variable [Fintype X] [Fintype Y] (A : Adj X Y)

def ordered : Finset (Box X Y) := univ.filter (Valid A)

theorem ordered_card : (ordered A).card = ∑ i, load A i := by
  rw [ordered, card_filter, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type (f := fun p : X × X =>
    ∑ q : Y × Y, if Valid A (p,q) then 1 else 0)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [← card_filter]
  split
  next h =>
    have he : (univ.filter fun q : Y × Y => Valid A ((i,k),q)) = (common A i k).offDiag := by
      ext q
      rw [mem_filter, mem_offDiag]
      simp only [mem_univ, true_and, Valid, common, mem_filter]
      tauto
    rw [he, offDiag_card, fall, Nat.mul_sub_one]
  next h =>
    simp [Valid,h]

variable [LinearOrder X] [LinearOrder Y]

def rectangles :=
  ((ordered A).filter fun q => q.1.1 < q.1.2).filter fun q => q.2.1 < q.2.2

@[simp] theorem mem_rectangles (q : Box X Y) :
    q ∈ rectangles A ↔ (Valid A q ∧ q.1.1 < q.1.2) ∧ q.2.1 < q.2.2 := by
  simp [rectangles, ordered]

theorem load_sum : ∑ i, load A i = 4 * (rectangles A).card := by
  have a := halve (ordered A) (fun q => (q.1.swap,q.2)) (fun q => q.1.1)
    (fun _ => rfl) (by simp [ordered, Valid]; grind)
    (by simp [ordered, Valid]; grind)
  have b := halve ((ordered A).filter fun q => q.1.1 < q.1.2)
    (fun q => (q.1,q.2.swap)) (fun q => q.2.1)
    (fun _ => rfl) (by simp [ordered, Valid]; grind)
    (by simp [ordered, Valid]; grind)
  rw [← ordered_card, a]
  exact (congrArg (2 * ·) b).trans (by rw [← mul_assoc]; rfl)

end RankC4
