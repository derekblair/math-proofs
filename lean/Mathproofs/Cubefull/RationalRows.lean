import Mathproofs.Cubefull.Orientation

namespace CubefullSearch.IntBox

structure QRow where
  a0 : ℚ
  a1 : ℚ
  a2 : ℚ
  a3 : ℚ
  a4 : ℚ
  a5 : ℚ
  b : ℚ
  deriving DecidableEq

def QRow.eval (r : QRow) (x : Fin 6 → ℚ) : ℚ :=
  r.a0*x 0+r.a1*x 1+r.a2*x 2+r.a3*x 3+r.a4*x 4+r.a5*x 5+r.b

def QRow.ofInt (r : Row) : QRow :=
  ⟨r.a0,r.a1,r.a2,r.a3,r.a4,r.a5,r.b⟩

def QRow.constant (c : ℚ) : QRow :=
  ⟨0,0,0,0,0,0,c⟩

def QRow.add (r s : QRow) : QRow :=
  ⟨r.a0+s.a0,r.a1+s.a1,r.a2+s.a2,r.a3+s.a3,r.a4+s.a4,r.a5+s.a5,r.b+s.b⟩

def QRow.sub (r s : QRow) : QRow :=
  ⟨r.a0-s.a0,r.a1-s.a1,r.a2-s.a2,r.a3-s.a3,r.a4-s.a4,r.a5-s.a5,r.b-s.b⟩

def QRow.scale (r : QRow) (c : ℚ) : QRow :=
  ⟨c*r.a0,c*r.a1,c*r.a2,c*r.a3,c*r.a4,c*r.a5,c*r.b⟩

theorem QRow.eval_ofInt (r : Row) (x : Fin 6 → ℚ) :
    (QRow.ofInt r).eval x = r.eval x := rfl

theorem QRow.eval_constant (c : ℚ) (x : Fin 6 → ℚ) :
    (QRow.constant c).eval x = c := by
  simp [QRow.constant, QRow.eval]

theorem QRow.eval_add (r s : QRow) (x : Fin 6 → ℚ) :
    (r.add s).eval x = r.eval x + s.eval x := by
  simp only [QRow.add, QRow.eval]
  ring

theorem QRow.eval_sub (r s : QRow) (x : Fin 6 → ℚ) :
    (r.sub s).eval x = r.eval x - s.eval x := by
  simp only [QRow.sub, QRow.eval]
  ring

theorem QRow.eval_scale (r : QRow) (c : ℚ) (x : Fin 6 → ℚ) :
    (r.scale c).eval x = c * r.eval x := by
  simp only [QRow.scale, QRow.eval]
  ring

/-- A positive common denominator performs a logically exact conversion
from a rational comparison row to the integer checker. -/
def matchingRow (r : Row) (d : ℕ) (rational : QRow) : Bool :=
  decide (0 < d ∧ QRow.ofInt r = rational.scale (d : ℚ))

theorem matchingRow_eval (r : Row) (d : ℕ) (q : QRow)
    (h : matchingRow r d q = true) (x : Fin 6 → ℚ) :
    0 < (d : ℚ) ∧ r.eval x = (d : ℚ) * q.eval x := by
  have hd : 0 < d ∧ QRow.ofInt r = q.scale (d : ℚ) := of_decide_eq_true h
  refine ⟨by exact_mod_cast hd.1, ?_⟩
  rw [← QRow.eval_ofInt r x, hd.2, QRow.eval_scale]

def legRow (A a₁ a₂ h : QRow) (i : Fin 3) : QRow :=
  if i = 0 then (A.sub h).scale (1/2) else if i = 1 then a₁.sub h else a₂.sub h

theorem legRow_eval (A a₁ a₂ h : QRow) (i : Fin 3) (x : Fin 6 → ℚ) :
    (legRow A a₁ a₂ h i).eval x =
      leg (A.eval x) (a₁.eval x) (a₂.eval x) (h.eval x) i := by
  by_cases h0 : i = 0
  · simp [legRow, leg, h0, QRow.eval_scale, QRow.eval_sub]
    <;> ring
  · by_cases h1 : i = 1
    · simp [legRow, leg, h0, h1, QRow.eval_sub]
    · simp [legRow, leg, h0, h1, QRow.eval_sub]

def termRow (f A a₁ a₂ G g₁ g₂ h : QRow) (α β : ℚ) : Term → QRow
  | .left i => (f.add h).add ((legRow A a₁ a₂ h i).scale (1/3))
  | .right j => (f.add h).add ((legRow G g₁ g₂ h j).scale (1/3))
  | .cross i j => (f.add h).add (((legRow A a₁ a₂ h i).scale α).add
                                 ((legRow G g₁ g₂ h j).scale β))

theorem termRow_eval (f A a₁ a₂ G g₁ g₂ h : QRow) (α β : ℚ) (i : Term)
    (x : Fin 6 → ℚ) :
    (termRow f A a₁ a₂ G g₁ g₂ h α β i).eval x =
      term (f.eval x) (A.eval x) (a₁.eval x) (a₂.eval x)
        (G.eval x) (g₁.eval x) (g₂.eval x) α β (h.eval x) i := by
  cases i <;> simp [termRow, term, QRow.eval_add, QRow.eval_scale, legRow_eval]

def failedRow (f A a₁ a₂ G g₁ g₂ h : QRow) (α β R : ℚ) (i : Term) : QRow :=
  (QRow.constant R).sub (termRow f A a₁ a₂ G g₁ g₂ h α β i)

theorem checkedRow_sound (f A a₁ a₂ G g₁ g₂ k : QRow) (α β h R : ℚ) (i : Term)
    (r : Row) (d : ℕ) (x : Fin 6 → ℚ)
    (matchRow : matchingRow r d (failedRow f A a₁ a₂ G g₁ g₂ k α β R i) = true)
    (hh : h ≤ k.eval x) (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α+β ≤ 1)
    (bad : R ≤ term (f.eval x) (A.eval x) (a₁.eval x) (a₂.eval x)
      (G.eval x) (g₁.eval x) (g₂.eval x) α β h i) : r.eval x ≤ 0 := by
  obtain ⟨hd,hr⟩ := matchingRow_eval _ _ _ matchRow x
  rw [hr, failedRow, QRow.eval_sub, QRow.eval_constant, termRow_eval]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd)
    (sub_nonpos.mpr (le_trans bad (term_mono _ _ _ _ _ _ _ _ _ _ _ hh ha hb hab i)))

namespace RealFixture

def a1 : QRow := ⟨1,0,0,0,0,0,0⟩
def a2 : QRow := ⟨0,0,0,1,0,0,0⟩
def b1 : QRow := ⟨0,1,0,0,0,0,0⟩
def b2 : QRow := ⟨0,0,0,0,1,0,0⟩
def a : QRow := a1.add a2
def b : QRow := b1.add b2
def c : QRow := ⟨0,0,1,0,0,1,0⟩
def plane : QRow := a.scale (9/16)
def concrete : Row := ⟨-7625,0,-12000,-7625,0,-12000,2964⟩

/-- This is the first left-leg row in the (3,4) orientation on the
original unsplit box, not a floating-point sample. -/
theorem row_identity :
    matchingRow concrete 12000 (failedRow c a a1 a2 b b1 b2 plane
      (3/14) (4/14) (247/1000) (.left 0)) = true := by decide +kernel

theorem real_fixture_sound (x : Fin 6 → ℚ) (ha : 0 ≤ a.eval x)
    (hb : b.eval x ≤ 1/2)
    (bad : 247/1000 ≤ term (c.eval x) (a.eval x) (a1.eval x) (a2.eval x)
      (b.eval x) (b1.eval x) (b2.eval x) (3/14) (4/14)
      ((9/8)*(a.eval x*b.eval x)) (.left 0)) : concrete.eval x ≤ 0 := by
  have hu : (9/8 : ℚ)*(a.eval x*b.eval x) ≤ plane.eval x := by
    rw [plane,QRow.eval_scale]
    have hh := h_plane_first (a.eval x) (b.eval x) 0 (1/2) ha hb
    convert hh using 1 <;> ring
  exact checkedRow_sound c a a1 a2 b b1 b2 plane (3/14) (4/14) _
    (247/1000) (.left 0) concrete 12000 x row_identity hu
    (by norm_num) (by norm_num) (by norm_num) bad

end RealFixture

end CubefullSearch.IntBox

#print axioms CubefullSearch.IntBox.checkedRow_sound

#print axioms CubefullSearch.IntBox.RealFixture.real_fixture_sound
