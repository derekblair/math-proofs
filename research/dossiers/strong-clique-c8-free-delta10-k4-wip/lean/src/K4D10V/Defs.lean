module

public import KGen.CycleInterp_Perm
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.VecNotation

/-!
  `K4D10V.Defs`: abstract closing data for cell (5,2) at Δ = 10 (PROOF §V, §Q; checks/q52_reduce_d10.py, w5_d10.py;
  native, Neon review pending). On `Fin 5`, non-edge indicators `b` (b = 1: non-edge of G[U]) and counts `n`:
  `W50Closes` (weight-8 cycle + SDR), `K4Cl` (Lemma K4P), `K4PCl` (K4P′, |N(v) − k0| ≤ 9), `LQCl` (Lemma Q 2-path,
  needs a dense 5-vertex Q), `ResCl` (the e_out = 7, F = K3 residual, closed by hand in `K4D10V.Graph`).
  `W5H k X n b`: n antitone, k + |F| ≤ Σ n, n_i ≤ 6 + d_F(i), and the extra closer `X`.
-/

namespace K4D10V

open KGen

@[expose] public section

/-- weight-8 `{1,2}`-cycle with SDR capacities `t + 3 ≤ n` is impossible. -/
def W50Closes (b : Fin 5 → Fin 5 → ℕ) (n : Fin 5 → ℕ) : Prop :=
  ∀ (L : ℕ) (hL : 3 ≤ L) (cyc : Fin L → Fin 5), Function.Injective cyc →
    ∀ (eL : List (Fin L)), eL.Nodup → L + eL.length = 8 →
    (∀ i : Fin L, i ∈ eL ↔ b (cyc i) (cyc (succMod L (by omega) i)) = 1) →
    (∀ (t : ℕ) (ht : t < eL.length),
      t + 3 ≤ n (cyc eL[t]) ∧ t + 3 ≤ n (cyc (succMod L (by omega) eL[t]))) → False

/-- Lemma K4P (`K4D10M.k4sl`). -/
def K4Cl (b : Fin 5 → Fin 5 → ℕ) (n : Fin 5 → ℕ) : Prop :=
  ∀ k0 k1 k2 k3 v : Fin 5, [k0, k1, k2, k3, v].Nodup →
    b k0 k1 = 0 → b k0 k2 = 0 → b k0 k3 = 0 → b k1 k2 = 0 → b k1 k3 = 0 → b k2 k3 = 0 →
    b v k0 = 1 → b v k1 = 1 → b v k2 = 1 → b v k3 = 1 →
    ∀ r0 r1 r2 r3 : ℕ, r0 + 2 ≤ n k0 → r1 + 2 ≤ n k1 → r2 + 2 ≤ n k2 → r3 + 2 ≤ n k3 →
    r0 + 2 ≤ n v → r1 + 2 ≤ n v → r2 + 2 ≤ n v → r3 + 2 ≤ n v →
    5 ≤ n k0 → 5 ≤ n k1 → 5 ≤ n k2 → 5 ≤ n k3 → 5 ≤ n v → 10 < r0 + r1 + r2 + r3 → False

/-- Lemma K4P′: a K4 `k0 x y z`, `v` adjacent to `k0` only. -/
def K4PCl (b : Fin 5 → Fin 5 → ℕ) (n : Fin 5 → ℕ) : Prop :=
  ∀ k0 x y z v : Fin 5, [k0, x, y, z, v].Nodup →
    b k0 x = 0 → b k0 y = 0 → b k0 z = 0 → b x y = 0 → b x z = 0 → b y z = 0 → b v k0 = 0 →
    b v x = 1 → b v y = 1 → b v z = 1 →
    ∀ ry rz : ℕ, ry + 2 ≤ n y → ry + 2 ≤ n v → rz + 2 ≤ n z → rz + 2 ≤ n v →
    5 ≤ n x → 5 ≤ n z → 5 ≤ n v → 9 < ry + rz → False

/-- Lemma Q (`K4D10M.LQ.lemmaQ`): a 2-path `x y z` of G[U] with n_x, n_z ≥ 3. -/
def LQCl (b : Fin 5 → Fin 5 → ℕ) (n : Fin 5 → ℕ) : Prop :=
  ∀ x y z : Fin 5, [x, y, z].Nodup → b x y = 0 → b y z = 0 → 3 ≤ n x → 3 ≤ n z → False

/-- the residual F = K3 on {0, 1, 2}, n ≥ (8, 8, 8, 6, 6). -/
def ResCl (b : Fin 5 → Fin 5 → ℕ) (n : Fin 5 → ℕ) : Prop :=
  b 0 1 = 1 → b 0 2 = 1 → b 1 2 = 1 → b 0 3 = 0 → b 0 4 = 0 → b 1 3 = 0 → b 1 4 = 0 → b 2 3 = 0 → b 2 4 = 0 →
    b 3 4 = 0 → 8 ≤ n 0 → 8 ≤ n 1 → 8 ≤ n 2 → 6 ≤ n 3 → 6 ≤ n 4 → False

/-- tree context. -/
structure W5H (k : ℕ) (X : Prop) (n : Fin 5 → ℕ) (b : Fin 5 → Fin 5 → ℕ) : Prop where
  hC : W50Closes b n
  hK4 : K4Cl b n
  hK4P : K4PCl b n
  hX : X
  hb : ∀ i j, b i j = 0 ∨ b i j = 1
  hs : ∀ i j, b i j = b j i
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
  h1 : k + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 1 2 + b 1 3 + b 1 4 + b 2 3 + b 2 4 + b 3 4) ≤ n 0 + n 1 + n 2 + n 3 + n 4
  h20 : n 0 ≤ 6 + (b 0 1 + b 0 2 + b 0 3 + b 0 4)
  h21 : n 1 ≤ 6 + (b 0 1 + b 1 2 + b 1 3 + b 1 4)
  h22 : n 2 ≤ 6 + (b 0 2 + b 1 2 + b 2 3 + b 2 4)
  h23 : n 3 ≤ 6 + (b 0 3 + b 1 3 + b 2 3 + b 3 4)
  h24 : n 4 ≤ 6 + (b 0 4 + b 1 4 + b 2 4 + b 3 4)
  o0 : n 1 ≤ n 0
  o1 : n 2 ≤ n 1
  o2 : n 3 ≤ n 2
  o3 : n 4 ≤ n 3

end
end K4D10V
