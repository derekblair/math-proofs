import Final

namespace TokushigeFiveBlocks

/-- Hamming distance from the center in row `i` to the marked word
with a constant shift `t` applied to every coordinate. -/
def diagonalDistance (ms : List AbsoluteMark) (i : Fin 5) (t : Color) : Nat :=
  ms.countP (fun p => decide (p.2+t ≠ p.1 i))

theorem diagonalDistance_add_hue
    (ms : List AbsoluteMark) (i : Fin 5) (t : Color) :
    diagonalDistance ms i t + absoluteHue ms i (0-t) = ms.length := by
  have he : ∀ (w u t : Color), (w+t=u) ↔ (w-u=0-t) := by decide
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [diagonalDistance, absoluteHue, List.countP_cons, decide_eq_true_eq] at ih ⊢
    by_cases h : m.2+t=m.1 i
    · have hh := (he m.2 (m.1 i) t).mp h
      simp [h, hh] at ih ⊢; omega
    · have hh : m.2-m.1 i ≠ 0-t := fun hh => h ((he m.2 (m.1 i) t).mpr hh)
      simp [h, hh] at ih ⊢; omega

theorem distance_band_equiv (h d n k i : Nat) (hn : n=3*k+1) (hd : d+h=n) :
    (-(i : Int) ≤ (h : Int)-k ∧ (h : Int)-k ≤ (i : Int)+1) ↔
    (-3*((i : Int)+1) < 2*(n : Int)-3*(d : Int) ∧
       2*(n : Int)-3*(d : Int) < 3*((i : Int)+1)) := by omega

/-- Denominator-cleared form of the first five strict inequalities
in Tokushige's problem, simultaneously for all three diagonal shifts. -/
theorem tokushige_first_five_distances
    (xs : List AbsoluteCol) (hm : xs.length%3=1) :
    ∃ (ms : List AbsoluteMark), ms.map Prod.fst=xs ∧
    ∀ (i : Fin 5) (t : Color),
      -3*((i.val : Int)+1) <
        2*(xs.length : Int)-3*(diagonalDistance ms i t : Int) ∧
      2*(xs.length : Int)-3*(diagonalDistance ms i t : Int) <
        3*((i.val : Int)+1) := by
  obtain ⟨ms,k,he,hn,_,_,_,hb⟩ := first_five_calibrated xs hm
  have hl : ms.length=xs.length := by simpa using congrArg List.length he
  refine ⟨ms,he,?_⟩
  intro i t
  exact (distance_band_equiv _ _ _ k _ hn ((diagonalDistance_add_hue ms i t).trans hl)).mp
    (hb i (0-t))
#print axioms diagonalDistance_add_hue
#print axioms distance_band_equiv
#print axioms tokushige_first_five_distances
end TokushigeFiveBlocks
