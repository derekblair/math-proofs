import HasseDispatchRows

/-! The two sign tests and the three setup scans run before the
first unsigned dispatch. Derive the entire register file at that
dispatch from the input of the signed routine. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
open Routines Transfer
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def input (w : ℕ) := Routines.alu (enc (w+1) 1) (enc (w+1) 1) [] [] [] [] []
def output (w : ℕ) := Routines.alu [] [] (enc (w+1) 1) [] [] [] []

private theorem load (y : List Bool) :
    Trace divPass.prog (some (.inl (.load false false))) (Routines.alu y y [] [] [] [] [])
      (pc .start) (Routines.alu [] y (Div.zeroes y) y.reverse [] [] []) (3*(y.length+1)) := by
  have a := mount_at (p := divPass.prog) (ρ := lhsFactor) (r := transduce pass)
    (ι := fun _ => .inl (.load false false)) (ε := fun _ => .inl (.zero false false))
    (a := ()) (e := ()) (fun _ => rfl) (Routines.alu y y [] [] [] [] [])
    (S₀ := Routines.alu y y [] [] [] [] []) (S₁ := Routines.alu [] y [] y.reverse [] [] [])
    (by simp) (by simp) (move_trace y [])
  have b := mount_at (p := divPass.prog) (ρ := rhsZero) (r := fork id (fun _ => false))
    (ι := fun _ => .inl (.zero false false)) (ε := fun _ => .inl (.back false false))
    (a := ()) (e := ()) (fun _ => rfl) (Routines.alu [] y [] y.reverse [] [] [])
    (S₀ := Routines.alu [] y [] y.reverse [] [] [])
    (S₁ := Routines.alu [] [] (Div.zeroes y) y.reverse y.reverse [] [])
    (by simp) (by simp [Div.zeroes]) (fork_trace id (fun _ => false) y [] [])
  have c := mount_at (p := divPass.prog) (ρ := savedRhs) (r := transduce pass)
    (ι := fun _ => .inl (.back false false)) (ε := fun _ => .inl (.run false false .start))
    (a := ()) (e := ()) (fun _ => rfl) (Routines.alu [] [] (Div.zeroes y) y.reverse y.reverse [] [])
    (S₀ := Routines.alu [] [] (Div.zeroes y) y.reverse y.reverse [] [])
    (S₁ := Routines.alu [] y (Div.zeroes y) y.reverse [] [] [])
    (by simp) (by simp) (move_trace y.reverse [])
  rw [List.length_reverse] at c
  rw [show 3*(y.length+1) = y.length+1+(y.length+1+(y.length+1)) by omega]
  exact (a.append b).append c

private theorem bounds (w : ℕ) (pos : 0 < w) : -(2:ℤ)^w ≤ 1 ∧ (1:ℤ) < 2^w := by
  have lt : (1:ℕ) < 2^w := Nat.one_lt_pow pos.ne' (by decide)
  have h : (1:ℤ) < 2^w := by exact_mod_cast lt
  omega

theorem setup (w : ℕ) (pos : 0 < w) :
    Trace divPass.prog (some (.inl (.signA false))) (input w)
      (pc .start) (ready w 0) (7*(w+2)) := by
  obtain ⟨lo,hi⟩ := bounds w pos
  have a := stage_lhs w 1 lo hi (enc (w+1) 1) [] [] [] []
  have b := stage_rhs w false 1 lo hi (enc (w+1) 1) [] [] [] []
  have c := load (enc (w+1) 1)
  rw [enc_length] at c
  simp only [show ¬ (1:ℤ) < 0 by decide,decide_false,↓reduceIte,Int.natAbs_one,Nat.cast_one] at a b
  have word : enc (w+1) 1 = true :: zeros w := by
    symm
    apply enc_of_mod (by simp [zeros])
    rw [value,zeros,zero_word]
    rfl
  have file : Routines.alu [] (enc (w+1) 1) (Div.zeroes (enc (w+1) 1))
      (enc (w+1) 1).reverse [] [] [] = ready w 0 := by
    rw [Div.zeroes,enc_length,word,ready,marked]
    simp [zeros]
  rw [file] at c
  rw [show 7*(w+2) = 3*(w+2)+(w+2+(w+2)+(w+2+(w+2))) by omega]
  exact (a.append b).append c

theorem finish (w : ℕ) (pos : 0 < w) :
    Trace divPass.prog (some (.inl (.signA false))) (input w)
      (some (.inr ())) (output w) (11*(w+2)+Div.ticks (w+1) (w+1)) := by
  obtain ⟨lo,hi⟩ := bounds w pos
  have path := div_trace w 1 1 1 (by decide) (by decide) lo hi lo hi
  have cost : divCost w false false = 11*(w+2)+Div.ticks (w+1) (w+1) := by
    simp [divCost]
    omega
  rw [← cost]
  exact path

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
