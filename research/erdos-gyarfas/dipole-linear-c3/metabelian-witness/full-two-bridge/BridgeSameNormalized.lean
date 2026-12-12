import BridgePhase
import BridgeMoving
import BridgeFar

namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit
variable {F : Type} (A V : Rev F)

theorem phase_sep_three (x : F)
    (h1 : phase A x 1 ≠ x) (h2 : phase A x 2 ≠ x) (h3 : phase A x 3 ≠ x)
    (i j : ℤ) (lo : -3≤i-j) (hi : i-j≤3) (hne : i≠j) : phase A x i≠phase A x j := by
  have neg (k : ℤ) (h : phase A x k ≠ x) : phase A x (-k)≠x := by
    intro e
    apply h
    have e' := phase_shift_eq A x k (-k) 0 (e.trans (phase_zero A x).symm)
    simpa only [add_neg_cancel,add_zero,phase_zero] using e'.symm
  intro e
  have he := phase_shift_eq A x (-j) i j e
  rw [show -j+i=i-j by omega,neg_add_cancel,phase_zero] at he
  have h : i-j= -3 ∨ i-j= -2 ∨ i-j= -1 ∨ i-j=1 ∨ i-j=2 ∨ i-j=3 := by omega
  rcases h with h|h|h|h|h|h
  · exact neg 3 h3 (h ▸ he)
  · exact neg 2 h2 (h ▸ he)
  · exact neg 1 h1 (h ▸ he)
  · exact h1 (h ▸ he)
  · exact h2 (h ▸ he)
  · exact h3 (h ▸ he)

theorem same_normalized_orbit_dyadic (x : F) (ha : A.run x≠x)
    (same : railOrbit A x (V.run x))
    (sign : (∀ y,V.run (A.run y)=A.run (V.run y)) ∨
            (∀ y,V.run (A.run y)=A.rev (V.run y))) :
    FullCycle A A V 4 ∨ FullCycle A A V 8 ∨ FullCycle A A V 16 := by
  classical
  obtain ⟨c,hc⟩ := phase_of_orbit A same
  rcases sign with pos | neg
  · by_cases h4 : FullCycle A A V 4
    · exact Or.inl h4
    by_cases h8 : FullCycle A A V 8
    · exact Or.inr (Or.inl h8)
    have h1 : phase A x 1≠x := by simpa only [phase_one] using ha
    have eq2 : phase A x 2=A.run (A.run x) := by simpa only [phase_one] using (phase_step A x 1).symm
    have h2 : phase A x 2≠x := fun h => h4 (first_inclusion (period_two_c4 A A x ha (eq2.symm.trans h)))
    have eq3 : phase A x 3=A.run (A.run (A.run x)) := by simpa only [eq2] using (phase_step A x 2).symm
    have h3 : phase A x 3≠x := by
      intro h
      let y := A.run (A.run x)
      let z := A.run x
      have hy : y≠x := fun e => h2 (eq2.trans e)
      have hz : z≠x := ha
      have hyz : y≠z := fun e => ha (A.inj e)
      have qa : A.run y=x := eq3.symm.trans h
      exact h8 (period_three_chart_0 A A V x y z (Ne.symm hy) (Ne.symm hz) hyz qa rfl rfl)
    exact translation_chart_dyadic A V (phase A x) c (phase_step A x)
      (phase_commuting_translation A V x c hc pos) (phase_sep_three A x h1 h2 h3) (phase_shift_eq A x)
  · have eq : V.run (V.run x)=x := by
      calc
       _ = V.run (phase A x c) := congrArg V.run hc
       _ = phase A x (c-c) := phase_anti_reflection A V x c hc neg c
       _ = _ := by rw [sub_self,phase_zero]
    by_cases hv : V.run x=x
    · exact Or.inl (bridge_return_fixed A V A x hv)
    · exact Or.inr (Or.inl (bridge_return_period_two A V A x hv eq))

#print axioms same_normalized_orbit_dyadic
end OrderTwoFullSlits
