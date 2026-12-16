import MathProofs.TomarPencil.UniformSlices

/-! Three linear identities suffice to recover all translations in the
positive case. The mixed moment records the four omitted directions. -/
namespace TomarPencil.Uniform
open Finset Mixed

variable {B : Table} {E : Fifth} {s : Spread} {c : Col} {j : Ix}

def Positive (B : Table) : Prop := ∀ z, (B z).u = true ∧ (B z).w = true ∧ (B z).x = true

def q (B : Table) (z : Cell) := (B z).q
def r (B : Table) (z : Cell) := (B z).r
def moment (B : Table) (z : Cell) := form 2 z * q B z + form 3 z * r B z

def balanced (g : Cell → Ix) : Prop := ∀ i : Line, (∑ z ∈ slice i, g z) = 0

theorem Fits.sum_entries (f : Fits B s) (c : Col) (g : Cell → Ix) :
    (∑ x ∈ s.rows, g (entry B c x)) = ∑ z ∈ slice (s.lines c), g z := by
  rw [← f.project c]
  exact (sum_image (fun x k y t e => Classical.byContradiction
    fun n => f.symbols x k y t n c e)).symm

theorem Fits.digit_sum (f : Fits B s) (c : Col) : (∑ x ∈ s.rows, (entry B c x).2) = 0 :=
  (f.sum_entries c Prod.snd).trans (slice_data _).2.1

theorem Fits.line_sum (f : Fits B s) (c : Col) :
    (∑ x ∈ s.rows, (entry B c x).1 * (entry B c x).2) = slope (s.lines c).1 :=
  (f.sum_entries c (fun z => z.1*z.2)).trans (slice_data _).2.2

theorem Fits.slope_sum (f : Fits B s) :
    (∑ c : Col, slope (s.lines c).1) = 0 := by
  let d (c) := (s.lines c).1
  have all : univ.image d = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injective _ f.directions])
  calc
    _ = ∑ c ∈ univ.image d, slope c := (sum_image f.directions.injOn).symm
    _ = 0 := by rw [all]; decide

theorem Supported.balance (h : Supported B) (g : Cell → Ix)
    (v : ∀ s, Fits B s → (∑ x ∈ s.rows, g x.1) = 0) : balanced g := by
  rintro ⟨c,i⟩
  obtain ⟨s,t,k⟩ := h.witness c i
  rw [← t.cells k,sum_image t.inj]
  exact v s t

theorem Positive.first (a : Positive B) (h : Supported B) : balanced (q B) := by
  apply h.balance
  intro s f
  have eq (x : Row) : q B x.1 =
      (entry B 2 x).2 - (entry B 1 x).2 - (entry B 0 x).2 := by
    have t : ∀ u v w : Ix, w = v + u + w - v - u := by decide
    simpa [entry,Law.digit,q,act,(a x.1).1,(a x.1).2.1] using t x.2.1 x.2.2 (B x.1).q
  rw [sum_congr rfl (fun x _ => eq x),sum_sub_distrib,sum_sub_distrib,
    f.digit_sum,f.digit_sum,f.digit_sum]; decide

theorem Positive.second (a : Positive B) (h : Supported B) : balanced (r B) := by
  apply h.balance
  intro s f
  have eq (x : Row) : r B x.1 =
      (entry B 3 x).2 - (entry B 1 x).2 + (entry B 0 x).2 := by
    have t : ∀ u v w : Ix, w = v + 2*u + w - v + u := by decide
    simpa [entry,Law.digit,r,act,(a x.1).1,(a x.1).2.2] using t x.2.1 x.2.2 (B x.1).r
  rw [sum_congr rfl (fun x _ => eq x),sum_add_distrib,sum_sub_distrib,
    f.digit_sum,f.digit_sum,f.digit_sum]; decide

theorem Positive.weight (a : Positive B) (x : Row) :
    moment B x.1 = ∑ c : Col, (entry B c x).1 * (entry B c x).2 := by
  have all : ∀ u i y b t w : Ix, (i+u)*t + (i+2*u)*w =
      u*y + i*b + (i+u)*(b+y+t) + (i+2*u)*(b+2*y+w) := by decide
  have e (g : Col → Ix) : (∑ c, g c) = g 0 + g 1 + g 2 + g 3 := by
    simp [Col,Fin.sum_univ_succ,add_assoc]
  rw [e]
  simpa [entry,moment,form,Law.digit,act,(a x.1).1,(a x.1).2.1,(a x.1).2.2,q,r] using
    all x.1.1 x.1.2 x.2.1 x.2.2 (B x.1).q (B x.1).r

theorem Positive.third (a : Positive B) (h : Supported B) : balanced (moment B) := by
  apply h.balance
  intro s f
  rw [sum_congr rfl (fun x _ => a.weight x),sum_comm,
    sum_congr rfl (fun c _ => f.line_sum c),f.slope_sum]

end TomarPencil.Uniform
