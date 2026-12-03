module

public import KGen.CycleInterp_Perm
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.VecNotation

/-!
  `K4D10W.Defs`: the abstract (7,0) closing data at Δ = 10 (PROOF §M; native, Neon review pending).
  `W70Closes` (weight-8 cycle + SDR, copied from K4D11.W70Defs) and the four class closers (Lemma K4P, K4P′ with
  |N(v) − k0| ≤ 9, class 5, class 1), all on `Fin 7` with non-edge indicators `b` (b = 1: non-edge) and counts `n`.
  `W70H p n b` is the tree context: `P = {i < p}` (n ≥ 5), the rest n ≤ 4, n antitone, Σ n ≥ 29 + |F|, n_i ≤ 4 + d_F(i).
-/

namespace K4D10W

open KGen

@[expose] public section

/-- weight-8 `{1,2}`-cycle with SDR capacities `t + 3 ≤ n` is impossible (copy of `K4D11.W70Closes`). -/
def W70Closes (b : Fin 7 → Fin 7 → ℕ) (n : Fin 7 → ℕ) : Prop :=
  ∀ (L : ℕ) (hL : 3 ≤ L) (cyc : Fin L → Fin 7), Function.Injective cyc →
    ∀ (eL : List (Fin L)), eL.Nodup → L + eL.length = 8 →
    (∀ i : Fin L, i ∈ eL ↔ b (cyc i) (cyc (succMod L (by omega) i)) = 1) →
    (∀ (t : ℕ) (ht : t < eL.length),
      t + 3 ≤ n (cyc eL[t]) ∧ t + 3 ≤ n (cyc (succMod L (by omega) eL[t]))) → False

/-- Lemma K4P (`K4D10M.k4sl`): a K4 `k0..k3` and `v` adjacent to none of it. -/
def K4Cl (b : Fin 7 → Fin 7 → ℕ) (n : Fin 7 → ℕ) : Prop :=
  ∀ k0 k1 k2 k3 v : Fin 7, [k0, k1, k2, k3, v].Nodup →
    b k0 k1 = 0 → b k0 k2 = 0 → b k0 k3 = 0 → b k1 k2 = 0 → b k1 k3 = 0 → b k2 k3 = 0 →
    b v k0 = 1 → b v k1 = 1 → b v k2 = 1 → b v k3 = 1 →
    ∀ r0 r1 r2 r3 : ℕ, r0 + 2 ≤ n k0 → r1 + 2 ≤ n k1 → r2 + 2 ≤ n k2 → r3 + 2 ≤ n k3 →
    r0 + 2 ≤ n v → r1 + 2 ≤ n v → r2 + 2 ≤ n v → r3 + 2 ≤ n v →
    5 ≤ n k0 → 5 ≤ n k1 → 5 ≤ n k2 → 5 ≤ n k3 → 5 ≤ n v → 10 < r0 + r1 + r2 + r3 → False

/-- Lemma K4P′: a K4 `k0 x y z`, `v` adjacent to `k0` only (common realizers inside `N(v) − k0`, ≤ 9). -/
def K4PCl (b : Fin 7 → Fin 7 → ℕ) (n : Fin 7 → ℕ) : Prop :=
  ∀ k0 x y z v : Fin 7, [k0, x, y, z, v].Nodup →
    b k0 x = 0 → b k0 y = 0 → b k0 z = 0 → b x y = 0 → b x z = 0 → b y z = 0 → b v k0 = 0 →
    b v x = 1 → b v y = 1 → b v z = 1 →
    ∀ ry rz : ℕ, ry + 2 ≤ n y → ry + 2 ≤ n v → rz + 2 ≤ n z → rz + 2 ≤ n v →
    5 ≤ n x → 5 ≤ n z → 5 ≤ n v → 9 < ry + rz → False

/-- class 5 (`K4D10M.class5`); `a` relabels `Fin 7` (positions 0, 4, 5, 6 are used). -/
def C5Cl (b : Fin 7 → Fin 7 → ℕ) (n : Fin 7 → ℕ) : Prop :=
  ∀ a : Fin 7 → Fin 7, Function.Injective a →
    b (a 4) (a 5) = 0 → b (a 4) (a 6) = 0 → b (a 0) (a 4) = 1 → b (a 0) (a 5) = 1 → b (a 0) (a 6) = 1 →
    10 ≤ n (a 0) → 8 ≤ n (a 4) → 9 ≤ n (a 5) → 9 ≤ n (a 6) → False

/-- class 1 (`K4D10M.class1`); `a` relabels `Fin 7`. -/
def C1Cl (b : Fin 7 → Fin 7 → ℕ) (n : Fin 7 → ℕ) : Prop :=
  ∀ a : Fin 7 → Fin 7, Function.Injective a →
    b (a 0) (a 1) = 0 → b (a 0) (a 2) = 0 → b (a 0) (a 3) = 0 → b (a 0) (a 4) = 0 → b (a 1) (a 2) = 0 →
    b (a 1) (a 3) = 0 → b (a 1) (a 4) = 0 → b (a 5) (a 6) = 0 → b (a 2) (a 3) = 1 → b (a 5) (a 2) = 1 →
    b (a 5) (a 3) = 1 → b (a 5) (a 4) = 1 → b (a 6) (a 2) = 1 → b (a 6) (a 3) = 1 → b (a 6) (a 4) = 1 →
    8 ≤ n (a 2) → 8 ≤ n (a 3) → 8 ≤ n (a 4) → 3 ≤ n (a 5) → 3 ≤ n (a 6) → False

/-- tree context at split point `p`. -/
structure W70H (p : ℕ) (n : Fin 7 → ℕ) (b : Fin 7 → Fin 7 → ℕ) : Prop where
  hC : W70Closes b n
  hK4 : K4Cl b n
  hK4P : K4PCl b n
  hC5 : C5Cl b n
  hC1 : C1Cl b n
  hb : ∀ i j, b i j = 0 ∨ b i j = 1
  hs : ∀ i j, b i j = b j i
  q01 : b 0 1 ≤ 1
  q02 : b 0 2 ≤ 1
  q03 : b 0 3 ≤ 1
  q04 : b 0 4 ≤ 1
  q05 : b 0 5 ≤ 1
  q06 : b 0 6 ≤ 1
  q12 : b 1 2 ≤ 1
  q13 : b 1 3 ≤ 1
  q14 : b 1 4 ≤ 1
  q15 : b 1 5 ≤ 1
  q16 : b 1 6 ≤ 1
  q23 : b 2 3 ≤ 1
  q24 : b 2 4 ≤ 1
  q25 : b 2 5 ≤ 1
  q26 : b 2 6 ≤ 1
  q34 : b 3 4 ≤ 1
  q35 : b 3 5 ≤ 1
  q36 : b 3 6 ≤ 1
  q45 : b 4 5 ≤ 1
  q46 : b 4 6 ≤ 1
  q56 : b 5 6 ≤ 1
  h1 : 29 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 0 5 + b 0 6 + b 1 2 + b 1 3 + b 1 4 + b 1 5 + b 1 6 + b 2 3 + b 2 4 + b 2 5 + b 2 6 + b 3 4 + b 3 5 + b 3 6 + b 4 5 + b 4 6 + b 5 6) ≤ n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6
  h20 : n 0 ≤ 4 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 0 5 + b 0 6)
  h21 : n 1 ≤ 4 + (b 0 1 + b 1 2 + b 1 3 + b 1 4 + b 1 5 + b 1 6)
  h22 : n 2 ≤ 4 + (b 0 2 + b 1 2 + b 2 3 + b 2 4 + b 2 5 + b 2 6)
  h23 : n 3 ≤ 4 + (b 0 3 + b 1 3 + b 2 3 + b 3 4 + b 3 5 + b 3 6)
  h24 : n 4 ≤ 4 + (b 0 4 + b 1 4 + b 2 4 + b 3 4 + b 4 5 + b 4 6)
  h25 : n 5 ≤ 4 + (b 0 5 + b 1 5 + b 2 5 + b 3 5 + b 4 5 + b 5 6)
  h26 : n 6 ≤ 4 + (b 0 6 + b 1 6 + b 2 6 + b 3 6 + b 4 6 + b 5 6)
  o0 : n 1 ≤ n 0
  o1 : n 2 ≤ n 1
  o2 : n 3 ≤ n 2
  o3 : n 4 ≤ n 3
  o4 : n 5 ≤ n 4
  o5 : n 6 ≤ n 5
  hP : ∀ i : Fin 7, i.val < p → 5 ≤ n i
  hX : ∀ i : Fin 7, p ≤ i.val → n i ≤ 4

end
end K4D10W
