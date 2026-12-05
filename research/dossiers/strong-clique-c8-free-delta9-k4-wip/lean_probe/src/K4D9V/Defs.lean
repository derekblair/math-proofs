module

public import K4D10V.Defs

/-!
  `K4D9V.Defs`: abstract tree context for cell (5,1) at Δ = 9 (phase B5; w51d9/s5_9.py, `w5` verbatim at D = 9; native,
  Neon review pending). On `Fin 5`, non-edge indicators `b` (b = 1: non-edge of G[U]) and counts `n`; the closer is the
  Δ-free `K4D10V.W50Closes` (weight-8 cycle + SDR). `W59H n b`: n antitone, 30 + |F| ≤ Σ n (|C| ≥ 43, e_out ≤ hD 1 = 3,
  e(G[U]) = 10 − |F|), n_i ≤ 5 + d_F(i). No Lemma K4P leaf (s5_9.py 30 0 0: 156 leaves, 63 empty + 93 cycle, 0 open).
-/

namespace K4D9V

open KGen K4D10V

@[expose] public section

/-- tree context. -/
structure W59H (n : Fin 5 → ℕ) (b : Fin 5 → Fin 5 → ℕ) : Prop where
  hC : W50Closes b n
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
  h1 : 30 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 1 2 + b 1 3 + b 1 4 + b 2 3 + b 2 4 + b 3 4) ≤ n 0 + n 1 + n 2 + n 3 + n 4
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
end K4D9V
