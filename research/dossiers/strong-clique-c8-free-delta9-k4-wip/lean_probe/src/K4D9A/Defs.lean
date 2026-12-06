module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Nodup

/-!
K4D9A.Defs — the abstract (numeric) gate-0A closers on `Fin 7` (native, Neon review pending).
`b i j = 1` iff `u_i ≁ u_j` (and `b i i = 1`), `n i = |X_i|` (C-neighbours of `u_i` in W),
`capV b v = 2 + Σ_j b v j` bounds `|N_W(u_v)|` at Δ = 9 (`|N_U(u_v)| = 7 − Σ_j b v j`).
SL-realizer counts appear as `r` with `r + 2 ≤ n s`, `r + 2 ≤ n t` (so `r ≤ |CN(W, u_s, u_t)|` by SL).
Each closer is proved for graphs in `K4D9A.Close` from the graph lemmas of `K4D9A.Rules` / `K4D9A.Paths`.
-/

@[expose] public section
namespace K4D9A

abbrev B7 := Fin 7 → Fin 7 → ℕ

def capV (b : B7) (v : Fin 7) : ℕ := 2 + b v 0 + b v 1 + b v 2 + b v 3 + b v 4 + b v 5 + b v 6

/-- K13P: u0 ~ x, y, z; v ≁ x, y, z -/
def K13PCl (b : B7) (n : Fin 7 → ℕ) : Prop :=
  ∀ u0 x y z v : Fin 7, [v, u0, x, y, z].Nodup → b u0 x = 0 → b u0 y = 0 → b u0 z = 0 →
    b v x = 1 → b v y = 1 → b v z = 1 → ∀ rx ry rz : ℕ, rx + 2 ≤ n x → rx + 2 ≤ n v → ry + 2 ≤ n y →
    ry + 2 ≤ n v → rz + 2 ≤ n z → rz + 2 ≤ n v → 3 ≤ rx → 3 ≤ ry → 3 ≤ rz → capV b v < rx + ry + rz → False

/-- P3W: v ≁ a, c, d; a is the middle (largest) -/
def P3WCl (b : B7) (n : Fin 7 → ℕ) : Prop :=
  ∀ v a c d : Fin 7, [v, a, c, d].Nodup → b v a = 1 → b v c = 1 → b v d = 1 →
    ∀ ra rc rd : ℕ, ra + 2 ≤ n a → ra + 2 ≤ n v → rc + 2 ≤ n c → rc + 2 ≤ n v → rd + 2 ≤ n d → rd + 2 ≤ n v →
    4 ≤ ra → 3 ≤ rc → 3 ≤ rd → (4 ≤ rc ∨ 4 ≤ rd) → capV b v < ra + rc → capV b v < ra + rd → False

/-- P5_Pair with the U-path x p1 p2 p3 y (0 connectors) -/
def P50Cl (b : B7) (n : Fin 7 → ℕ) : Prop :=
  ∀ v x y p1 p2 p3 : Fin 7, [v, x, p1, p2, p3, y].Nodup → b v x = 1 → b v y = 1 →
    b x p1 = 0 → b p1 p2 = 0 → b p2 p3 = 0 → b p3 y = 0 → 3 ≤ n v → 3 ≤ n x → 3 ≤ n y → False

/-- P5_Pair with x − c − p − q − y (connector c ∈ CN(x, p), r ≥ 4) -/
def P51eCl (b : B7) (n : Fin 7 → ℕ) : Prop :=
  ∀ v x y p q : Fin 7, [v, x, p, q, y].Nodup → b v x = 1 → b v y = 1 → b x p = 1 → b p q = 0 → b q y = 0 →
    ∀ r : ℕ, r + 2 ≤ n x → r + 2 ≤ n p → 4 ≤ r → 3 ≤ n v → 3 ≤ n x → 3 ≤ n y → False

/-- P5_Pair with x − p − c − q − y (connector c ∈ CN(p, q), r ≥ 4) -/
def P51mCl (b : B7) (n : Fin 7 → ℕ) : Prop :=
  ∀ v x y p q : Fin 7, [v, x, p, q, y].Nodup → b v x = 1 → b v y = 1 → b x p = 0 → b p q = 1 → b q y = 0 →
    ∀ r : ℕ, r + 2 ≤ n p → r + 2 ≤ n q → 4 ≤ r → 3 ≤ n v → 3 ≤ n x → 3 ≤ n y → False

/-- P5_Pair with x − c1 − p − c2 − y (r1 ≥ 4 on (x, p), r2 ≥ 5 on (p, y)) -/
def P52Cl (b : B7) (n : Fin 7 → ℕ) : Prop :=
  ∀ v x y p : Fin 7, [v, x, p, y].Nodup → b v x = 1 → b v y = 1 → b x p = 1 → b p y = 1 →
    ∀ r1 r2 : ℕ, r1 + 2 ≤ n x → r1 + 2 ≤ n p → r2 + 2 ≤ n p → r2 + 2 ≤ n y → 4 ≤ r1 → 5 ≤ r2 →
    3 ≤ n v → 3 ≤ n x → 3 ≤ n y → False

/-- P5P4_Pair with U-paths x p1 p2 p3 y and x q1 q2 y -/
def P54Cl (b : B7) (n : Fin 7 → ℕ) : Prop :=
  ∀ v x y p1 p2 p3 q1 q2 : Fin 7, [v, x, p1, p2, p3, y].Nodup → [v, x, q1, q2, y].Nodup → b v x = 1 → b v y = 1 →
    b x p1 = 0 → b p1 p2 = 0 → b p2 p3 = 0 → b p3 y = 0 → b x q1 = 0 → b q1 q2 = 0 → b q2 y = 0 →
    2 ≤ n v → 2 ≤ n x → 3 ≤ n y → False

/-- P4_Edge with the U-path a1 q1 q2 a2 -/
def P4ECl (b : B7) (n : Fin 7 → ℕ) : Prop :=
  ∀ v1 v2 a1 a2 q1 q2 : Fin 7, [v1, v2, a1, q1, q2, a2].Nodup → b v1 v2 = 0 → b a1 a2 = 0 → b v1 a1 = 1 →
    b v2 a2 = 1 → b a1 q1 = 0 → b q1 q2 = 0 → b q2 a2 = 0 → 3 ≤ n v1 → 3 ≤ n v2 → 3 ≤ n a1 → 3 ≤ n a2 →
    (4 ≤ n v1 ∨ 4 ≤ n v2 ∨ 4 ≤ n a1 ∨ 4 ≤ n a2) → False

/-- all gate-0A closers -/
structure Cl9A (b : B7) (n : Fin 7 → ℕ) : Prop where
  k13p : K13PCl b n
  p3w : P3WCl b n
  p50 : P50Cl b n
  p51e : P51eCl b n
  p51m : P51mCl b n
  p52 : P52Cl b n
  p54 : P54Cl b n
  p4e : P4ECl b n

end K4D9A
end
