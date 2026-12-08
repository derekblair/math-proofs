import Haar319FirstRowAgree

namespace Haar319Matrix

def chosenWeights (c : Fin 3) : Fin 8 → F251 :=
  if c = 1 then weightsA else weightsB

theorem chosenWeight_succ (c : Fin 3) (j : Fin 7) :
    chosenWeights c j.succ = (((if c.val = 1 then 1 else Haar319Row.ws[j.val]!) : Nat) : F251) := by
  by_cases hc : c = 1
  · subst c
    simp [chosenWeights,weightsA]
  · have hn : c.val ≠ 1 := by
      intro he
      exact hc (Fin.ext he)
    fin_cases j <;> simp [chosenWeights,hc,hn,weightsB,Haar319Row.ws]

theorem asMatrix_port_ne_zero (c : Fin 3) (hc : c ≠ 0) :
    asMatrix (port c) = bidiag (chosenWeights c) := by
  by_cases ha : c = 1
  · simp [port,chosenWeights,ha,asMatrix,genA,upperPort,bidiagUnit]
  · simp [port,chosenWeights,hc,ha,asMatrix,genB,upperPort,bidiagUnit]

def realMove (pos : Bool) (u : genGroup) (c : Fin 3) : genGroup :=
  u * (if pos then port c else (port c)⁻¹)

theorem firstRow_concrete (pos : Bool) (u : genGroup) (c : Fin 3) :
    Haar319Row.rowMove pos c.val (firstRow (asMatrix u)) =
      firstRow (asMatrix (realMove pos u c)) := by
  by_cases hc : c = 0
  · subst c
    cases pos <;> simp [Haar319Row.rowMove,realMove,port]
  · have hn : c.val ≠ 0 := by
      intro he
      exact hc (Fin.ext he)
    apply firstRow_move_of_recurrence _ _ _ hn pos ((asMatrix_upper u).2 0)
      ((asMatrix_upper (realMove pos u c)).2 0)
    intro j
    dsimp only
    rw [← chosenWeight_succ c j]
    cases pos with
    | true =>
      change asMatrix (u*port c) 0 j.succ =
        asMatrix u 0 j.succ + asMatrix u 0 j.castSucc * chosenWeights c j.succ
      rw [asMatrix_mul, asMatrix_port_ne_zero c hc, right_succ]
    | false =>
      change asMatrix (u*(port c)⁻¹) 0 j.succ =
        asMatrix u 0 j.succ - asMatrix (u*(port c)⁻¹) 0 j.castSucc * chosenWeights c j.succ
      have he : asMatrix (u*(port c)⁻¹) * bidiag (chosenWeights c) = asMatrix u := by
        rw [← asMatrix_port_ne_zero c hc, ← asMatrix_mul]
        simp [mul_assoc]
      exact ((right_inverse_iff _ _ _).mp he).2 0 j

#print axioms firstRow_concrete
end Haar319Matrix
