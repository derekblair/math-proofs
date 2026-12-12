import Mathlib.Tactic
import Mathlib.RingTheory.Radical.NatInt
import CubefullNormalForm

namespace CubefullMordell

/-- Factorizations of consecutive positive integers, with the two residual coefficients. -/
structure Input where
  U : ℤ
  V : ℤ
  q : ℤ
  r : ℤ
  a : ℤ
  b : ℤ
  q_pos : 0 < q
  r_pos : 0 < r
  a_pos : 0 < a
  b_pos : 0 < b
  left_factor : U = q * a^3
  right_factor : V = r * b^3
  consecutive : V = U + 1

namespace Input

def R (d : Input) : ℤ := d.q * d.r
def S (d : Input) : ℤ := d.U + d.V

theorem R_pos (d : Input) : 0 < d.R := mul_pos d.q_pos d.r_pos

theorem U_pos (d : Input) : 0 < d.U := by
  rw [d.left_factor]
  exact mul_pos d.q_pos (pow_pos d.a_pos _)

theorem V_pos (d : Input) : 0 < d.V := by
  rw [d.right_factor]
  exact mul_pos d.r_pos (pow_pos d.b_pos _)

theorem S_pos (d : Input) : 0 < d.S := add_pos d.U_pos d.V_pos

theorem sum_sq (d : Input) : d.S^2 = 4*d.U*d.V + 1 := by
  unfold S
  rw [d.consecutive]
  ring

theorem factor_product (d : Input) : d.U*d.V = d.R*(d.a*d.b)^3 := by
  rw [d.left_factor, d.right_factor, R]
  ring

theorem recover (d : Input) :
    Odd d.S ∧ (d.S-1)/2 = d.U ∧ (d.S+1)/2 = d.V := by
  have hc := d.consecutive
  unfold S
  refine ⟨⟨d.U, by omega⟩, by omega, by omega⟩

/-- Odd-coefficient scaling; the identity itself does not require oddness. -/
theorem large_scale (d : Input) :
    let X := 4*d.R*d.a*d.b
    let Y := 4*d.R*d.S
    let k := 16*d.R^2
    0 < X ∧ 0 < Y ∧ 0 < k ∧ Y^2 = X^3 + k ∧ Y/(4*d.R) = d.S := by
  have hR := d.R_pos
  have hS := d.S_pos
  have ha := d.a_pos
  have hb := d.b_pos
  dsimp
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_⟩
  · calc
      (4*d.R*d.S)^2 = 16*d.R^2*d.S^2 := by ring
      _ = 16*d.R^2*(4*(d.U*d.V)+1) := by rw [d.sum_sq]; ring
      _ = (4*d.R*d.a*d.b)^3 + 16*d.R^2 := by rw [d.factor_product]; ring
  · exact Int.mul_ediv_cancel_left d.S (by positivity)

/-- If R is even, its smaller scaling reduces the size of the constant. -/
theorem even_scale (d : Input) (s : ℤ) (hs : d.R = 2*s) :
    let X := d.R*d.a*d.b
    let Y := s*d.S
    let k := s^2
    0 < X ∧ 0 < Y ∧ 0 < k ∧ Y^2 = X^3 + k ∧ Y/s = d.S := by
  have hR := d.R_pos
  have hS := d.S_pos
  have ha := d.a_pos
  have hb := d.b_pos
  have hspos : 0 < s := by omega
  dsimp
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_⟩
  · calc
      (s*d.S)^2 = s^2*d.S^2 := by ring
      _ = s^2*(4*(d.U*d.V)+1) := by rw [d.sum_sq]; ring
      _ = (d.R*d.a*d.b)^3 + s^2 := by rw [d.factor_product, hs]; ring
  · exact Int.mul_ediv_cancel_left d.S (by positivity)

end Input

/-- Turn the canonical normal form into the cube coefficient and its cube
base. The radical condition follows because the coefficient divides the
square of the base. -/
theorem canonical_to_cube {n : ℕ} (d : CubefullNormalForm.Decomposition n) :
    let q := d.b*d.c^2
    let A := d.a*d.b*d.c
    0 < q ∧ 0 < A ∧ n = q*A^3 ∧ UniqueFactorizationMonoid.radical q ∣ A := by
  have ha := Nat.pos_of_ne_zero d.a_ne
  have hb := Nat.pos_of_ne_zero d.b_squarefree.ne_zero
  have hc := Nat.pos_of_ne_zero d.c_squarefree.ne_zero
  dsimp
  refine ⟨by positivity, by positivity, d.eq_product.trans (by ring), ?_⟩
  apply (UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd (by positivity)).mp
  exact ⟨2, d.a^2*d.b, by ring⟩

/-- Given any two canonical normal forms for consecutive natural numbers,
construct the positive integer input to the Mordell transfer. -/
def canonical_pair {u v : ℕ} (du : CubefullNormalForm.Decomposition u)
    (dv : CubefullNormalForm.Decomposition v) (h : v = u+1) : Input where
  U := u
  V := v
  q := (du.b*du.c^2 : ℕ)
  r := (dv.b*dv.c^2 : ℕ)
  a := (du.a*du.b*du.c : ℕ)
  b := (dv.a*dv.b*dv.c : ℕ)
  q_pos := by exact_mod_cast (canonical_to_cube du).1
  r_pos := by exact_mod_cast (canonical_to_cube dv).1
  a_pos := by exact_mod_cast (canonical_to_cube du).2.1
  b_pos := by exact_mod_cast (canonical_to_cube dv).2.1
  left_factor := by exact_mod_cast (canonical_to_cube du).2.2.1
  right_factor := by exact_mod_cast (canonical_to_cube dv).2.2.1
  consecutive := by exact_mod_cast h

/-- Select the published scaling by parity. The odd case records actual
oddness even though the larger-scale identity holds for all inputs. -/
theorem Input.parity_transfer (d : Input) :
    ∃ X Y k : ℤ, 0 < X ∧ 0 < Y ∧ 0 < k ∧ Y^2 = X^3+k ∧
      ((Odd d.R ∧ X = 4*d.R*d.a*d.b ∧ Y = 4*d.R*d.S ∧ k = 16*d.R^2) ∨
      (∃ s : ℤ, d.R = 2*s ∧ X = d.R*d.a*d.b ∧ Y = s*d.S ∧ k = s^2)) := by
  rcases Int.even_or_odd d.R with h | h
  · obtain ⟨s, hs⟩ := h
    have hs' : d.R = 2*s := by omega
    obtain ⟨hX,hY,hk,heq,_⟩ := d.even_scale s hs'
    exact ⟨_,_,_,hX,hY,hk,heq,Or.inr ⟨s,hs',rfl,rfl,rfl⟩⟩
  · obtain ⟨hX,hY,hk,heq,_⟩ := d.large_scale
    exact ⟨_,_,_,hX,hY,hk,heq,Or.inl ⟨h,rfl,rfl,rfl⟩⟩

end CubefullMordell
