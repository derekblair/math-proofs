import MathProofs.Erdos151.RamseyDualCuts

/-! The numerical inputs for the two active residuals. The external
enumerations in tight_catalogue.py and seven_extensions.py are not
imported as proofs. All six claims are explicit parameters. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

def Floor (V : Type*) (k n e : ℕ) : Prop :=
  ∀ {A : SimpleGraph V} {T : Finset V}, Thin A T k → T.card = n → 2 * e ≤ mass A T

structure Inputs (V : Type*) : Prop where
  seven23 : ∀ T : Finset V, RamseyOn T 23 7
  at25 : Floor V 7 25 65
  at26 : Floor V 7 26 73
  at27 : Floor V 7 27 83
  at28 : Floor V 7 28 93
  at29 : Floor V 7 29 102

def seven (n : ℕ) : ℕ :=
  if n = 25 then 65 else if n = 26 then 73 else if n = 27 then 83
  else if n = 28 then 93 else if n = 29 then 102 else edgeFloor 7 n

def eight (n : ℕ) : ℕ :=
  if n = 32 then 101 else if n = 33 then 113 else if n = 34 then 125
  else if n = 35 then 136 else if n = 36 then 145 else edgeFloor 8 n

variable {V : Type*} {A : SimpleGraph V} {T : Finset V}

theorem ramsey_of_floor [Fintype V] {k n e : ℕ} (f : Floor V k n e) (lt : n * k < 2 * e)
    (S : Finset V) : RamseyOn S n (k + 1) := by
  apply ramsey_of_saturated (k := k)
  intro G U size sat
  have ub := sum_le_sum (s := U) fun _ u => sat.toThin.deg u
  rw [sum_const,smul_eq_mul,size] at ub
  exact (not_le.mpr lt) ((f sat.toThin size).trans ub)

variable [Fintype V] (p : Inputs V)
include p

theorem Inputs.lowerSeven (h : Thin A T 7) : 2 * seven T.card ≤ mass A T := by
  unfold seven
  split_ifs with a b c d e
  · exact p.at25 h a
  · exact p.at26 h b
  · exact p.at27 h c
  · exact p.at28 h d
  · exact p.at29 h e
  exact (edge_bounds 7 (by decide) h).2

theorem Inputs.lowerEight (h : Thin A T 8) : 2 * eight T.card ≤ mass A T := by
  have low (v : V) (u : v ∈ T) := p.lowerSeven (h.away u)
  unfold eight
  split_ifs with a b c d e
  · exact h.raise_floor (e := 101) a seven low 7 157 (by decide) (by decide) (by decide +kernel)
  · exact h.raise_floor (e := 113) b seven low 9 163 (by decide) (by decide) (by decide +kernel)
  · exact h.raise_floor (e := 125) c seven low 14 146 (by decide) (by decide) (by decide +kernel)
  · exact h.raise_floor (e := 136) d seven low 13 170 (by decide) (by decide) (by decide +kernel)
  · exact h.raise_floor (e := 145) e seven low 35 10 (by decide) (by decide) (by decide +kernel)
  exact (edge_bounds 8 (by decide) h).2

theorem Inputs.edges34 : Floor V 8 34 125 := by
  intro G S h n
  have t := p.lowerEight h
  rw [n] at t
  exact t

theorem Inputs.edges35 : Floor V 8 35 136 := by
  intro G S h n
  have t := p.lowerEight h
  rw [n] at t
  exact t

theorem Inputs.edges42 : Floor V 9 42 180 := by
  intro G S h n
  exact h.raise_floor (e := 180) n eight (fun _ u => p.lowerEight (h.away u))
    12 256 (by decide) (by decide) (by decide +kernel)

theorem Inputs.eight29 (S : Finset V) : RamseyOn S 29 8 :=
  ramsey_of_floor p.at29 (by decide) S

theorem Inputs.nine36 (S : Finset V) : RamseyOn S 36 9 := by
  have f : Floor V 8 36 145 := by
    intro G U h n
    have t := p.lowerEight h
    rw [n] at t
    exact t
  exact ramsey_of_floor f (by decide) S

theorem Inputs.ten43 (S : Finset V) : RamseyOn S 43 10 := by
  have f : Floor V 9 43 194 := by
    intro G U h n
    exact h.raise_floor (e := 194) n eight (fun _ u => p.lowerEight (h.away u))
      42 10 (by decide) (by decide) (by decide +kernel)
  exact ramsey_of_floor f (by decide) S

end Erdos151.ActiveCuts
