module

public import K4D10X.Defs

/-!
  `K4D9X.Defs`: abstract tree context for cell (6,0) at Δ = 9 (phase B5; w60d9/s6_9.py, `w6d` verbatim at D = 9; native,
  Neon review pending). On `Fin 6`, non-edge indicators `b` (b = 1: non-edge of G[U]) and counts `n`; the closer is the
  Δ-free `K4D10X.W60Closes` (weight-8 cycle + SDR). `W69H n b`: n antitone, 28 + |F| ≤ Σ n (e_out ≤ hD 0 = 0),
  n_i ≤ 4 + d_F(i). No Lemma K4P leaf is needed at Δ = 9 (s6_9.py: 1089 leaves, 222 empty + 867 cycle, 0 open).
-/

namespace K4D9X

open KGen K4D10X

@[expose] public section

/-- tree context. -/
structure W69H (n : Fin 6 → ℕ) (b : Fin 6 → Fin 6 → ℕ) : Prop where
  hC : W60Closes b n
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
  h1 : 28 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 0 5 + b 1 2 + b 1 3 + b 1 4 + b 1 5 + b 2 3 + b 2 4 + b 2 5 + b 3 4 + b 3 5 + b 4 5) ≤ n 0 + n 1 + n 2 + n 3 + n 4 + n 5
  h20 : n 0 ≤ 4 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 0 5)
  h21 : n 1 ≤ 4 + (b 0 1 + b 1 2 + b 1 3 + b 1 4 + b 1 5)
  h22 : n 2 ≤ 4 + (b 0 2 + b 1 2 + b 2 3 + b 2 4 + b 2 5)
  h23 : n 3 ≤ 4 + (b 0 3 + b 1 3 + b 2 3 + b 3 4 + b 3 5)
  h24 : n 4 ≤ 4 + (b 0 4 + b 1 4 + b 2 4 + b 3 4 + b 4 5)
  h25 : n 5 ≤ 4 + (b 0 5 + b 1 5 + b 2 5 + b 3 5 + b 4 5)
  o0 : n 1 ≤ n 0
  o1 : n 2 ≤ n 1
  o2 : n 3 ≤ n 2
  o3 : n 4 ≤ n 3
  o4 : n 5 ≤ n 4

end
end K4D9X
