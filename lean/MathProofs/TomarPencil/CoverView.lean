import MathProofs.TomarPencil.CoverChoice

/-! The 40 points consist of the 36 column symbols and the four
directions. The blocks are the 81 array rows and the 48 affine lines.
A view checks the packing against the original incidence predicates. -/
namespace TomarPencil.Uniform.Cover
open Finset

def num (x : Row) := 27*x.1.1.val + 9*x.1.2.val + 3*x.2.1.val + x.2.2.val
def lin (c : Col) (l : Line) := 81 + 12*c.val + 3*l.1.val + l.2.val
def label (c : Col) (e : Cell) := 9*c.val + 3*e.1.val + e.2.val
def axis (d : Col) := 36 + d.val

theorem num_lt (x) : num x < 81 := by unfold num; omega
theorem lin_ge (c l) : 81 ≤ lin c l := by unfold lin; omega
theorem lin_lt (c l) : lin c l < 129 := by unfold lin; omega
theorem label_lt (c e) : label c e < 36 := by unfold label; omega
theorem different (x c l) : num x ≠ lin c l := ne_of_lt ((num_lt x).trans_le (lin_ge c l))

theorem num_inj : Function.Injective num := by
  intro x y
  exact (by decide +kernel : ∀ x y : Row, num x = num y → x = y) _ _

theorem lin_eq {c d l m} : lin c l = lin d m ↔ c = d ∧ l = m :=
  (by decide +kernel : ∀ c d l m, lin c l = lin d m ↔ c = d ∧ l = m) _ _ _ _

theorem label_eq {c d x y} : label c x = label d y ↔ c = d ∧ x = y :=
  (by decide +kernel : ∀ c d x y, label c x = label d y ↔ c = d ∧ x = y) _ _ _ _

theorem num_surj (i : ℕ) (h : i < 81) : ∃ x, i = num x := by
  refine ⟨((⟨i/27,by omega⟩,⟨i/9%3,by omega⟩),(⟨i/3%3,by omega⟩,⟨i%3,by omega⟩)),?_⟩
  simp only [num]; omega

theorem block_kind (i : ℕ) (h : i < 129) : (∃ x, i = num x) ∨ (∃ c l, i = lin c l) := by
  by_cases u : i < 81
  · exact .inl (num_surj i u)
  refine .inr ⟨⟨(i-81)/12,by omega⟩,(⟨(i-81)/3%4,by omega⟩,⟨(i-81)%3,by omega⟩),?_⟩
  simp only [lin]; omega

theorem label_surj (i : ℕ) (h : i < 36) : ∃ c e, i = label c e := by
  refine ⟨⟨i/9,by omega⟩,(⟨i/3%3,by omega⟩,⟨i%3,by omega⟩),?_⟩
  simp only [label]; omega

structure View (B : Board) (T : Table) : Prop where
  row : ∀ x, B.rows (num x) = [label 0 (entry T 0 x),label 1 (entry T 1 x),
    label 2 (entry T 2 x),label 3 (entry T 3 x)]
  line : ∀ c l d e, label d e ∈ B.rows (lin c l) ↔ c = d ∧ form l.1 e = l.2
  dir : ∀ c l d, axis d ∈ B.rows (lin c l) ↔ d = l.1

namespace View
variable {B : Board} {T : Table} (v : View B T)
include v

theorem symbol (x c e) : label c e ∈ B.rows (num x) ↔ entry T c x = e := by
  rw [v.row]
  rcases four c with rfl|rfl|rfl|rfl <;> simp [label_eq,eq_comm]

theorem no_axis (x d) : axis d ∉ B.rows (num x) := by
  rw [v.row]
  have h (c e) : axis d ≠ label c e := by have := label_lt c e; unfold axis; omega
  simp [h]

omit v in
theorem distinct {i j : ℕ} (h : B.S.foot i &&& B.S.foot j = 0) {p}
    (a : p ∈ B.rows i) (b : p ∈ B.rows j) : False :=
  disjoint_bit h (listed.mpr a) (listed.mpr b)

theorem apart_rows {x y} (h : B.S.foot (num x) &&& B.S.foot (num y) = 0)
    (c : Col) : entry T c x ≠ entry T c y := fun e =>
  distinct h ((v.symbol x c _).mpr e) ((v.symbol y c _).mpr rfl)

theorem skip {x c l} (h : B.S.foot (num x) &&& B.S.foot (lin c l) = 0) :
    misses T x c l := fun e =>
  distinct h ((v.symbol _ _ _).mpr rfl) ((v.line c l c _).mpr ⟨rfl,e⟩)

theorem skew {c d l m} (h : B.S.foot (lin c l) &&& B.S.foot (lin d m) = 0) :
    c ≠ d ∧ l.1 ≠ m.1 := by
  have n : l.1 ≠ m.1 := fun e =>
    distinct h ((v.dir c l _).mpr e.symm) ((v.dir d m _).mpr rfl)
  refine ⟨?_,n⟩
  rintro rfl
  have a : ∀ i j : Line, i.1 ≠ j.1 → ∃ x, form i.1 x = i.2 ∧ form j.1 x = j.2 := by decide
  obtain ⟨x,t,u⟩ := a _ _ n
  exact distinct h ((v.line c l c x).mpr ⟨rfl,t⟩) ((v.line c m c x).mpr ⟨rfl,u⟩)

end View
end TomarPencil.Uniform.Cover
