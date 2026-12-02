module

public import KGen.CycleInterp_Perm
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.VecNotation

/-!
  `K4D10X.Defs`: abstract closing data for cells (6,0), (6,1) at Δ = 10 (PROOF §D, checks/w6d.py; native, Neon review
  pending). On `Fin 6`, non-edge indicators `b` (b = 1: non-edge of G[U]) and counts `n`: `W60Closes` (weight-8
  cycle + SDR) and `K4Cl` (Lemma K4P). `W60H n b`: n antitone, 32 + |F| ≤ Σ n (e_out ≤ hD 1 = 3), n_i ≤ 5 + d_F(i).
-/

namespace K4D10X

open KGen

@[expose] public section

/-- weight-8 `{1,2}`-cycle with SDR capacities `t + 3 ≤ n` is impossible. -/
def W60Closes (b : Fin 6 → Fin 6 → ℕ) (n : Fin 6 → ℕ) : Prop :=
  ∀ (L : ℕ) (hL : 3 ≤ L) (cyc : Fin L → Fin 6), Function.Injective cyc →
    ∀ (eL : List (Fin L)), eL.Nodup → L + eL.length = 8 →
    (∀ i : Fin L, i ∈ eL ↔ b (cyc i) (cyc (succMod L (by omega) i)) = 1) →
    (∀ (t : ℕ) (ht : t < eL.length),
      t + 3 ≤ n (cyc eL[t]) ∧ t + 3 ≤ n (cyc (succMod L (by omega) eL[t]))) → False

/-- Lemma K4P (`K4D10M.k4sl`): a K4 `k0..k3` and `v` adjacent to none of it. -/
def K4Cl (b : Fin 6 → Fin 6 → ℕ) (n : Fin 6 → ℕ) : Prop :=
  ∀ k0 k1 k2 k3 v : Fin 6, [k0, k1, k2, k3, v].Nodup →
    b k0 k1 = 0 → b k0 k2 = 0 → b k0 k3 = 0 → b k1 k2 = 0 → b k1 k3 = 0 → b k2 k3 = 0 →
    b v k0 = 1 → b v k1 = 1 → b v k2 = 1 → b v k3 = 1 →
    ∀ r0 r1 r2 r3 : ℕ, r0 + 2 ≤ n k0 → r1 + 2 ≤ n k1 → r2 + 2 ≤ n k2 → r3 + 2 ≤ n k3 →
    r0 + 2 ≤ n v → r1 + 2 ≤ n v → r2 + 2 ≤ n v → r3 + 2 ≤ n v →
    5 ≤ n k0 → 5 ≤ n k1 → 5 ≤ n k2 → 5 ≤ n k3 → 5 ≤ n v → 10 < r0 + r1 + r2 + r3 → False

/-- tree context. -/
structure W60H (n : Fin 6 → ℕ) (b : Fin 6 → Fin 6 → ℕ) : Prop where
  hC : W60Closes b n
  hK4 : K4Cl b n
  hb : ∀ i j, b i j = 0 ∨ b i j = 1
  hs : ∀ i j, b i j = b j i
  q01 : b 0 1 ≤ 1
  q02 : b 0 2 ≤ 1
  q03 : b 0 3 ≤ 1
  q04 : b 0 4 ≤ 1
  q05 : b 0 5 ≤ 1
  q12 : b 1 2 ≤ 1
  q13 : b 1 3 ≤ 1
  q14 : b 1 4 ≤ 1
  q15 : b 1 5 ≤ 1
  q23 : b 2 3 ≤ 1
  q24 : b 2 4 ≤ 1
  q25 : b 2 5 ≤ 1
  q34 : b 3 4 ≤ 1
  q35 : b 3 5 ≤ 1
  q45 : b 4 5 ≤ 1
  h1 : 32 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 0 5 + b 1 2 + b 1 3 + b 1 4 + b 1 5 + b 2 3 + b 2 4 + b 2 5 + b 3 4 + b 3 5 + b 4 5) ≤ n 0 + n 1 + n 2 + n 3 + n 4 + n 5
  h20 : n 0 ≤ 5 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 0 5)
  h21 : n 1 ≤ 5 + (b 0 1 + b 1 2 + b 1 3 + b 1 4 + b 1 5)
  h22 : n 2 ≤ 5 + (b 0 2 + b 1 2 + b 2 3 + b 2 4 + b 2 5)
  h23 : n 3 ≤ 5 + (b 0 3 + b 1 3 + b 2 3 + b 3 4 + b 3 5)
  h24 : n 4 ≤ 5 + (b 0 4 + b 1 4 + b 2 4 + b 3 4 + b 4 5)
  h25 : n 5 ≤ 5 + (b 0 5 + b 1 5 + b 2 5 + b 3 5 + b 4 5)
  o0 : n 1 ≤ n 0
  o1 : n 2 ≤ n 1
  o2 : n 3 ≤ n 2
  o3 : n 4 ≤ n 3
  o4 : n 5 ≤ n 4

end
end K4D10X
