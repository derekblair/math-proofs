import Mathlib.Tactic
import Mathlib.RingTheory.Radical.NatInt

namespace CubefullThue

open UniqueFactorizationMonoid (radical)

structure Normalization where
  q : ℤ
  r : ℤ
  d : ℤ
  c : ℤ
  J : ℤ
  q_pos : 0 < q
  d_pos : 0 < d
  c_pos : 0 < c
  J_pos : 0 < J
  r_eq : r = d*c
  square_eq : r^2 = d^3*J

namespace Normalization

def D₀ (N : Normalization) : ℤ := N.q*N.J

theorem r_pos (N : Normalization) : 0 < N.r := N.r_eq ▸ mul_pos N.d_pos N.c_pos

theorem quot_eq (N : Normalization) : N.r/N.d = N.c := by
  rw [N.r_eq]
  exact Int.mul_ediv_cancel_left _ (ne_of_gt N.d_pos)

theorem J_quot_eq (N : Normalization) : N.r^2/N.d^3 = N.J := by
  rw [N.square_eq]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (ne_of_gt N.d_pos))

theorem original_parameter (N : Normalization) : N.q*N.r^2 = N.d^3*N.D₀ := by
  rw [N.square_eq, D₀]
  ring

theorem c_cube (N : Normalization) : N.c^3 = N.r*N.J := by
  have H : N.d^2 * (N.c^2-N.d*N.J) = 0 := by
    have h := N.square_eq
    rw [N.r_eq] at h
    linear_combination h
  have h : N.c^2 = N.d*N.J := sub_eq_zero.mp
    ((mul_eq_zero.mp H).resolve_left (pow_ne_zero _ (ne_of_gt N.d_pos)))
  calc
    N.c^3 = N.c * N.c^2 := by ring
    _ = N.r*N.J := by rw [h, N.r_eq]; ring

def RadDiv (z a : ℤ) : Prop := (radical z.natAbs : ℤ) ∣ a

def CubePair (N : Normalization) (s a b : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ RadDiv N.q a ∧ RadDiv N.r b ∧ N.r*b^3 - N.q*a^3 = s

def ThuePoint (N : Normalization) (s X Y : ℤ) : Prop :=
  0 < X ∧ 0 < Y ∧ N.c ∣ X ∧ RadDiv N.q Y ∧ RadDiv N.r (X/N.c) ∧
    X^3 - N.D₀*Y^3 = s*N.J

theorem thue_identity (N : Normalization) (a b : ℤ) :
    (N.c*b)^3 - N.D₀*a^3 = (N.r*b^3 - N.q*a^3)*N.J := by
  rw [D₀, mul_pow, N.c_cube]
  ring

theorem forward {N : Normalization} {s a b : ℤ} (h : N.CubePair s a b) :
    N.ThuePoint s (N.c*b) a := by
  obtain ⟨ha,hb,hq,hr,heq⟩ := h
  refine ⟨mul_pos N.c_pos hb, ha, ⟨b,rfl⟩, hq, ?_, ?_⟩
  · rwa [Int.mul_ediv_cancel_left _ (ne_of_gt N.c_pos)]
  · rw [N.thue_identity, heq]

theorem reverse {N : Normalization} {s X Y : ℤ} (h : N.ThuePoint s X Y) :
    N.CubePair s Y (X/N.c) ∧ N.c*(X/N.c) = X := by
  obtain ⟨hX,hY,⟨b,rfl⟩,hq,hr,heq⟩ := h
  rw [Int.mul_ediv_cancel_left _ (ne_of_gt N.c_pos)] at hr ⊢
  have hb : 0 < b := pos_of_mul_pos_right hX N.c_pos.le
  refine ⟨⟨hY,hb,hq,hr,?_⟩,rfl⟩
  rw [N.thue_identity] at heq
  exact (mul_right_cancel₀ (ne_of_gt N.J_pos)) heq

theorem positive_endpoints {N : Normalization} {s a b : ℤ} (h : N.CubePair s a b) :
    let U := N.q*a^3
    let V := N.r*b^3
    0 < U ∧ 0 < V ∧ V = U+s := by
  obtain ⟨ha,hb,_,_,heq⟩ := h
  exact ⟨mul_pos N.q_pos (pow_pos ha _),mul_pos N.r_pos (pow_pos hb _),by omega⟩

theorem consecutive_endpoints {N : Normalization} {s X Y : ℤ}
    (hs : s = 1 ∨ s = -1) (h : N.ThuePoint s X Y) :
    let U := N.q*Y^3
    let V := N.r*(X/N.c)^3
    0 < U ∧ 0 < V ∧ (V = U+1 ∨ U = V+1) := by
  obtain ⟨hu,hv,heq⟩ := positive_endpoints (reverse h).1
  dsimp at hu hv heq ⊢
  exact ⟨hu,hv,by rcases hs with rfl | rfl <;> omega⟩

theorem exists_iff (N : Normalization) (s : ℤ) :
    (∃ a b, N.CubePair s a b) ↔ ∃ X Y, N.ThuePoint s X Y := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨_,_,forward h⟩
  · rintro ⟨X,Y,h⟩
    exact ⟨_,_,(reverse h).1⟩

/-- Reversal of the sign by simultaneous negation is for the unrestricted
Thue equation, not for the positive-point filter. -/
theorem signed_iff (N : Normalization) (s X Y : ℤ) :
    X^3-N.D₀*Y^3 = s*N.J ↔ (-X)^3-N.D₀*(-Y)^3 = (-s)*N.J := by
  constructor <;> intro h <;> linear_combination -h

end Normalization

/-- For r=B C² the normalization has d=C, c=B C and J=B² C. -/
def ofResidual (q B C : ℤ) (hq : 0 < q) (hB : 0 < B) (hC : 0 < C) : Normalization where
  q := q
  r := B*C^2
  d := C
  c := B*C
  J := B^2*C
  q_pos := hq
  d_pos := hC
  c_pos := by positivity
  J_pos := by positivity
  r_eq := by ring
  square_eq := by ring

theorem radical_of_residual {B C : ℕ} (hB : Squarefree B)
    (hC : Squarefree C) (hBC : Nat.Coprime B C) :
    radical (B*C^2) = B*C := by
  rw [UniqueFactorizationMonoid.radical_mul
    (Nat.coprime_iff_isRelPrime.mp (hBC.pow_right 2))]
  rw [UniqueFactorizationMonoid.radical_pow _ (by decide : (2 : ℕ) ≠ 0)]
  rw [associated_iff_eq.mp
    (UniqueFactorizationMonoid.radical_associated hB.isRadical hB.ne_zero)]
  rw [associated_iff_eq.mp
    (UniqueFactorizationMonoid.radical_associated hC.isRadical hC.ne_zero)]

/-- Signed t selects the neighbor below a positive cube or the neighbor above
it. Keeping t signed means both neighbors use t³−1. -/
theorem signed_cube_neighbor (C : ℤ) (hC : 0 < C) :
    |C^3-1| = C^3-1 ∧ |(-C)^3-1| = C^3+1 := by
  have hc3 : 0 < C^3 := pow_pos hC _
  constructor
  · exact abs_of_nonneg (by omega)
  · rw [show (-C)^3-1 = -(C^3+1) by ring, abs_neg]
    exact abs_of_nonneg (by omega)

theorem signed_cube_neighbor_iff {C n : ℤ} (hC : 0 < C) :
    (|C^3-1| = n ↔ n+1 = C^3) ∧ (|(-C)^3-1| = n ↔ n = C^3+1) := by
  rw [(signed_cube_neighbor C hC).1, (signed_cube_neighbor C hC).2]
  constructor <;> constructor <;> intro h <;> omega

theorem signed_cube_factor (t : ℤ) :
    t^3-1 = (t-1)*(t^2+t+1) := by ring

/-- Coordinates in the basis (1,ω), with ω²=-1-ω. -/
def eisenMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1-x.2*y.2)

def eisenNorm (x : ℤ × ℤ) : ℤ := x.1^2-x.1*x.2+x.2^2

def eisenCube (a b : ℤ) : ℤ × ℤ := eisenMul (a,b) (eisenMul (a,b) (a,b))

theorem eisen_cube_coords (a b : ℤ) :
    eisenCube a b = (a^3+b^3-3*a*b^2, 3*a^2*b-3*a*b^2) := by
  simp only [eisenCube, eisenMul, Prod.mk.injEq]
  constructor <;> ring

theorem eisen_norm_mul (x y : ℤ × ℤ) :
    eisenNorm (eisenMul x y) = eisenNorm x * eisenNorm y := by
  unfold eisenNorm eisenMul
  ring

theorem eisen_coeff_cubic (u v a b : ℤ) :
    (eisenMul (u,v) (eisenCube a b)).2 =
      v*a^3+3*(u-v)*a^2*b-3*u*a*b^2+v*b^3 := by
  rw [eisen_cube_coords]
  unfold eisenMul
  ring

theorem eisen_point_norm {u v a b t : ℤ}
    (h : eisenMul (u,v) (eisenCube a b) = (t,-1)) :
    t^2+t+1 = eisenNorm (u,v) * eisenNorm (a,b)^3 := by
  have hn := congrArg eisenNorm h
  rw [eisen_norm_mul, eisenCube, eisen_norm_mul, eisen_norm_mul] at hn
  unfold eisenNorm at hn ⊢
  linear_combination -hn

/-- A binary cubic solution of right-hand side −1 recovers the signed cube
neighbor's quadratic factor by the coordinate norm. -/
theorem eisen_thue_recover {u v a b : ℤ}
    (h : v*a^3+3*(u-v)*a^2*b-3*u*a*b^2+v*b^3 = -1) :
    let t := (eisenMul (u,v) (eisenCube a b)).1
    eisenMul (u,v) (eisenCube a b) = (t,-1) ∧
    t^3-1 = (t-1)*(eisenNorm (u,v)*eisenNorm (a,b)^3) := by
  dsimp
  have hp : eisenMul (u,v) (eisenCube a b) =
      ((eisenMul (u,v) (eisenCube a b)).1,-1) :=
    Prod.ext rfl ((eisen_coeff_cubic u v a b).trans h)
  exact ⟨hp, (signed_cube_factor _).trans (congrArg (fun z => (_-1)*z)
    (eisen_point_norm hp))⟩

end CubefullThue
