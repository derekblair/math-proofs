module

public import K4D10V.Defs

/-!
  `K4D9Y.Defs`: abstract tree context for cell (5,2) at Δ = 9, band E = 4 (w52d9/s52.py, NEED = 29; native, Neon review
  pending). On `Fin 5`: non-edge indicators `b`, counts `n`. Closers: `K4D10V.W50Closes` and Lemma K4PCap (`K4C4`, `K4C3`,
  bounding inside `N(v) \ U`, |N(v) \ U| ≤ 9 − |N(v) ∩ U| = 4 + Σ_j b v j, b v v = 1). `W52H n b`: n antitone,
  29 + |F| ≤ Σ n (|C| ≥ 43, E ≤ 4, e(G[U]) = 10 − |F|), n_i ≤ 5 + d_F(i).
-/

namespace K4D9Y

open KGen K4D10V

@[expose] public section

/-- K4PCap, 4-set: K4 `k0..k3`, `v` non-adjacent to all four, `r_i ≤ min(n k_i, n v) − 2`, all `r_i ≥ 3`,
`4 + Σ_j b v j < Σ r_i`. -/
def K4C4 (b : Fin 5 → Fin 5 → ℕ) (n : Fin 5 → ℕ) : Prop :=
  ∀ k0 k1 k2 k3 v : Fin 5, [k0, k1, k2, k3, v].Nodup →
    b k0 k1 = 0 → b k0 k2 = 0 → b k0 k3 = 0 → b k1 k2 = 0 → b k1 k3 = 0 → b k2 k3 = 0 →
    b v k0 = 1 → b v k1 = 1 → b v k2 = 1 → b v k3 = 1 →
    ∀ r0 r1 r2 r3 : ℕ, r0 + 2 ≤ n k0 → r1 + 2 ≤ n k1 → r2 + 2 ≤ n k2 → r3 + 2 ≤ n k3 →
    r0 + 2 ≤ n v → r1 + 2 ≤ n v → r2 + 2 ≤ n v → r3 + 2 ≤ n v →
    3 ≤ r0 → 3 ≤ r1 → 3 ≤ r2 → 3 ≤ r3 → 4 + (b v 0 + b v 1 + b v 2 + b v 3 + b v 4) < r0 + r1 + r2 + r3 → False

/-- K4PCap, 3-set: K4 `{k0, x, y, z}`, `v ∉ {k0, x, y, z}` non-adjacent to `x, y, z`, `r_t ≤ min(n t, n v) − 2`,
all `r_t ≥ 3`, `4 + Σ_j b v j < r_x + r_y + r_z`. -/
def K4C3 (b : Fin 5 → Fin 5 → ℕ) (n : Fin 5 → ℕ) : Prop :=
  ∀ k0 x y z v : Fin 5, [k0, x, y, z, v].Nodup →
    b k0 x = 0 → b k0 y = 0 → b k0 z = 0 → b x y = 0 → b x z = 0 → b y z = 0 →
    b v x = 1 → b v y = 1 → b v z = 1 →
    ∀ rx ry rz : ℕ, rx + 2 ≤ n x → ry + 2 ≤ n y → rz + 2 ≤ n z →
    rx + 2 ≤ n v → ry + 2 ≤ n v → rz + 2 ≤ n v →
    3 ≤ rx → 3 ≤ ry → 3 ≤ rz → 4 + (b v 0 + b v 1 + b v 2 + b v 3 + b v 4) < rx + ry + rz → False

/-- tree context (E = 4). -/
structure W52H (n : Fin 5 → ℕ) (b : Fin 5 → Fin 5 → ℕ) : Prop where
  hC : W50Closes b n
  hK4 : K4C4 b n
  hK3 : K4C3 b n
  hb : ∀ i j, b i j = 0 ∨ b i j = 1
  hs : ∀ i j, b i j = b j i
  hd : ∀ i, b i i = 1
  q01 : b 0 1 ≤ 1
  q02 : b 0 2 ≤ 1
  q03 : b 0 3 ≤ 1
  q04 : b 0 4 ≤ 1
  q12 : b 1 2 ≤ 1
  q13 : b 1 3 ≤ 1
  q14 : b 1 4 ≤ 1
  q23 : b 2 3 ≤ 1
  q24 : b 2 4 ≤ 1
  q34 : b 3 4 ≤ 1
  h1 : 29 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 1 2 + b 1 3 + b 1 4 + b 2 3 + b 2 4 + b 3 4) ≤ n 0 + n 1 + n 2 + n 3 + n 4
  h20 : n 0 ≤ 5 + (b 0 1 + b 0 2 + b 0 3 + b 0 4)
  h21 : n 1 ≤ 5 + (b 0 1 + b 1 2 + b 1 3 + b 1 4)
  h22 : n 2 ≤ 5 + (b 0 2 + b 1 2 + b 2 3 + b 2 4)
  h23 : n 3 ≤ 5 + (b 0 3 + b 1 3 + b 2 3 + b 3 4)
  h24 : n 4 ≤ 5 + (b 0 4 + b 1 4 + b 2 4 + b 3 4)
  o0 : n 1 ≤ n 0
  o1 : n 2 ≤ n 1
  o2 : n 3 ≤ n 2
  o3 : n 4 ≤ n 3

end
end K4D9Y
