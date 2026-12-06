module

public import K4D10W.P2_00
public import K4D10W.P3_05
public import K4D10W.P4_70
public import K4D10W.P5_240
public import K4D10W.P6_72
public import K4D10W.P7_123

/-!
  `K4D10W.Abs`: the (7,0) abstract lemma at Δ = 10 (native, Neon review pending): antitone `n`, Σ n ≥ 29 + |F|,
  n_i ≤ 4 + d_F(i), `W70Closes` and the four class closers are contradictory. Split on p = #{n ≥ 5}.
-/

namespace K4D10W

open KGen

set_option linter.unusedVariables false

@[expose] public section

theorem w_abs {n : Fin 7 → ℕ} {b : Fin 7 → Fin 7 → ℕ} (hC : W70Closes b n) (hK4 : K4Cl b n) (hK4P : K4PCl b n)
    (hC5 : C5Cl b n) (hC1 : C1Cl b n) (hb : ∀ i j, b i j = 0 ∨ b i j = 1) (hs : ∀ i j, b i j = b j i)
    (hanti : Antitone n) (h1 : 29 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 0 5 + b 0 6 + b 1 2 + b 1 3 + b 1 4 + b 1 5 + b 1 6 + b 2 3 + b 2 4 + b 2 5 + b 2 6 + b 3 4 + b 3 5 + b 3 6 + b 4 5 + b 4 6 + b 5 6) ≤ n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6)
    (h20 : n 0 ≤ 4 + (b 0 1 + b 0 2 + b 0 3 + b 0 4 + b 0 5 + b 0 6)) (h21 : n 1 ≤ 4 + (b 0 1 + b 1 2 + b 1 3 + b 1 4 + b 1 5 + b 1 6)) (h22 : n 2 ≤ 4 + (b 0 2 + b 1 2 + b 2 3 + b 2 4 + b 2 5 + b 2 6)) (h23 : n 3 ≤ 4 + (b 0 3 + b 1 3 + b 2 3 + b 3 4 + b 3 5 + b 3 6)) (h24 : n 4 ≤ 4 + (b 0 4 + b 1 4 + b 2 4 + b 3 4 + b 4 5 + b 4 6)) (h25 : n 5 ≤ 4 + (b 0 5 + b 1 5 + b 2 5 + b 3 5 + b 4 5 + b 5 6)) (h26 : n 6 ≤ 4 + (b 0 6 + b 1 6 + b 2 6 + b 3 6 + b 4 6 + b 5 6)) : False := by
  have q : ∀ i j, b i j ≤ 1 := fun i j => (hb i j).elim (fun h => h ▸ Nat.zero_le 1) (fun h => h.le)
  have mk : ∀ p, (∀ i : Fin 7, i.val < p → 5 ≤ n i) → (∀ i : Fin 7, p ≤ i.val → n i ≤ 4) → W70H p n b :=
    fun p hP hX => ⟨hC, hK4, hK4P, hC5, hC1, hb, hs, q 0 1, q 0 2, q 0 3, q 0 4, q 0 5, q 0 6, q 1 2, q 1 3, q 1 4, q 1 5, q 1 6, q 2 3, q 2 4, q 2 5, q 2 6, q 3 4, q 3 5, q 3 6, q 4 5, q 4 6, q 5 6, h1, h20, h21, h22, h23, h24, h25, h26,
      hanti (by decide : (0 : Fin 7) ≤ 1), hanti (by decide : (1 : Fin 7) ≤ 2), hanti (by decide : (2 : Fin 7) ≤ 3),
      hanti (by decide : (3 : Fin 7) ≤ 4), hanti (by decide : (4 : Fin 7) ≤ 5), hanti (by decide : (5 : Fin 7) ≤ 6), hP, hX⟩
  by_cases c6 : 5 ≤ n 6
  · exact w_p7_ (mk 7 (fun i hi => c6.trans (hanti (show i ≤ (6 : Fin 7) from
      Fin.le_def.mpr (by rw [show ((6 : Fin 7) : ℕ) = 6 from rfl]; omega)))) (fun i hi => absurd i.2 (by omega)))
  by_cases c5 : 5 ≤ n 5
  · exact w_p6_ (mk 6 (fun i hi => c5.trans (hanti (show i ≤ (5 : Fin 7) from
      Fin.le_def.mpr (by rw [show ((5 : Fin 7) : ℕ) = 5 from rfl]; omega))))
      (fun i hi => (hanti (show (6 : Fin 7) ≤ i from
        Fin.le_def.mpr (by rw [show ((6 : Fin 7) : ℕ) = 6 from rfl]; omega))).trans (by omega)))
  by_cases c4 : 5 ≤ n 4
  · exact w_p5_ (mk 5 (fun i hi => c4.trans (hanti (show i ≤ (4 : Fin 7) from
      Fin.le_def.mpr (by rw [show ((4 : Fin 7) : ℕ) = 4 from rfl]; omega))))
      (fun i hi => (hanti (show (5 : Fin 7) ≤ i from
        Fin.le_def.mpr (by rw [show ((5 : Fin 7) : ℕ) = 5 from rfl]; omega))).trans (by omega)))
  by_cases c3 : 5 ≤ n 3
  · exact w_p4_ (mk 4 (fun i hi => c3.trans (hanti (show i ≤ (3 : Fin 7) from
      Fin.le_def.mpr (by rw [show ((3 : Fin 7) : ℕ) = 3 from rfl]; omega))))
      (fun i hi => (hanti (show (4 : Fin 7) ≤ i from
        Fin.le_def.mpr (by rw [show ((4 : Fin 7) : ℕ) = 4 from rfl]; omega))).trans (by omega)))
  by_cases c2 : 5 ≤ n 2
  · exact w_p3_ (mk 3 (fun i hi => c2.trans (hanti (show i ≤ (2 : Fin 7) from
      Fin.le_def.mpr (by rw [show ((2 : Fin 7) : ℕ) = 2 from rfl]; omega))))
      (fun i hi => (hanti (show (3 : Fin 7) ≤ i from
        Fin.le_def.mpr (by rw [show ((3 : Fin 7) : ℕ) = 3 from rfl]; omega))).trans (by omega)))
  by_cases c1 : 5 ≤ n 1
  · exact w_p2_ (mk 2 (fun i hi => c1.trans (hanti (show i ≤ (1 : Fin 7) from
      Fin.le_def.mpr (by rw [show ((1 : Fin 7) : ℕ) = 1 from rfl]; omega))))
      (fun i hi => (hanti (show (2 : Fin 7) ≤ i from
        Fin.le_def.mpr (by rw [show ((2 : Fin 7) : ℕ) = 2 from rfl]; omega))).trans (by omega)))
  have o : ∀ i j : Fin 7, i ≤ j → n j ≤ n i := fun i j h => hanti h
  have u2 := (o 1 2 (by decide)); have u3 := (o 1 3 (by decide)); have u4 := (o 1 4 (by decide))
  have u5 := (o 1 5 (by decide)); have u6 := (o 1 6 (by decide))
  have := q 0 1; have := q 0 2; have := q 0 3; have := q 0 4; have := q 0 5; have := q 0 6
  clear h21 h22 h23 h24 h25 h26 hC hK4 hK4P hC5 hC1 mk
  omega

end
end K4D10W
