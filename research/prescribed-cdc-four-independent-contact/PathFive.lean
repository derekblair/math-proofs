import Std
namespace PathFive

-- f is the forbidden output color and x is the chosen persistent axis.
def turn (x f : Nat) : Nat := 3-x-f

theorem keep {x f : Nat} (hx : x<3) (hf : f<3) (hne : f≠x) :
    turn x f < 3 ∧ turn x f ≠ x := by
  have : x≠f := Ne.symm hne
  unfold turn
  omega

theorem run_keep {x f : Nat} (hx : x<3) (hf : f<3) (hne : f≠x)
    (n : Nat) : (List.range n).foldl (fun s _ => turn x s) f < 3 ∧
      (List.range n).foldl (fun s _ => turn x s) f ≠ x := by
  suffices ∀ xs : List Nat, (xs.foldl (fun s _ => turn x s) f < 3) ∧
        (xs.foldl (fun s _ => turn x s) f ≠ x) from this _
  intro xs
  induction xs generalizing f with
  | nil => simpa using And.intro hf hne
  | cons a as ih =>
    simp only [List.foldl_cons]
    have h := keep hx hf hne
    exact ih h.1 h.2

theorem terminal_gap {x : Nat} (hx : x<3) :
    ∃ y, y<3 ∧ y≠x ∧ turn y x < 3 ∧ turn y x ≠ x := by
  by_cases h : x=0
  · exact ⟨1,by omega,by omega,by simp [turn,h],by simp [turn,h]⟩
  · refine ⟨0,by omega,by omega,?_,?_⟩ <;> simp [turn] <;> omega

theorem tripod_numerics (a b c : Nat)
    (hab : a+b≤4) (hac : a+c≤4) (hbc : b+c≤4) : a+b+c+1≤7 := by omega

theorem physical_kernel :
    (16 + 15*1190 + 2)*21295*26-2 = 9892975558 ∧
    9892975558 < (2:Nat)^34 := by decide

#print axioms run_keep
#print axioms terminal_gap
#print axioms tripod_numerics
#print axioms physical_kernel
end PathFive
