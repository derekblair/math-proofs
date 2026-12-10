import Haar319FirstRow

namespace Haar319Matrix

/-- The concrete update agrees with endpoint storage whenever the matrix
row obeys the positive or inverse bidiagonal recurrence. -/
theorem firstRow_move_of_recurrence (A B : Sq 7 F251) (c : Nat)
    (hc : c ≠ 0) (pos : Bool) (a0 : A 0 0 = 1) (b0 : B 0 0 = 1)
    (recurrence : ∀ j : Fin 7,
      let w := ((if c = 1 then 1 else Haar319Row.ws[j.val]!) : Nat)
      B 0 j.succ = if pos then A 0 j.succ + A 0 j.castSucc * (w : F251)
        else A 0 j.succ - B 0 j.castSucc * (w : F251)) :
    Haar319Row.rowMove pos c (firstRow A) = firstRow B := by
  let r := Haar319Row.rowMove pos c (firstRow A)
  have hr : r.size = 7 := by
    change (Haar319Row.rowMove pos c (firstRow A)).size = 7
    rw [rowMove_size, firstRow_size]
  have entry : ∀ k : Nat, ∀ h : k < 7, r[k]! = (B 0 (⟨k,h⟩ : Fin 7).succ).val := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let j : Fin 7 := ⟨k,hk⟩
      let d : Nat := if c = 1 then 1 else Haar319Row.ws[k]!
      have jr : j.val = k := rfl
      have e := rowMove_cell pos c (firstRow A) hc (firstRow_size A) j
      rw [jr] at e
      have ea : (firstRow A)[k]! = (A 0 j.succ).val := firstRow_entry A j
      have recurrence_j : B 0 j.succ = if pos then A 0 j.succ + A 0 j.castSucc * (d : F251)
          else A 0 j.succ - B 0 j.castSucc * (d : F251) := recurrence j
      change r[k]! = (B 0 j.succ).val
      have hp : (((if k = 0 then 1 else (if pos then firstRow A else r)[k-1]!) : Nat) : F251) =
          if pos then A 0 j.castSucc else B 0 j.castSucc := by
        by_cases hz : k = 0
        · have h0 : j.castSucc = 0 := by
            apply Fin.ext
            change k = 0
            exact hz
          rw [h0, a0, b0]
          cases pos <;> simp [hz]
        · have lt : k-1 < 7 := by omega
          have dk : (⟨k-1,lt⟩ : Fin 7).succ = j.castSucc := by
            apply Fin.ext
            simp only [Fin.val_succ, Fin.val_castSucc, jr]
            omega
          cases pos with
          | false =>
            have ev := ih (k-1) (by omega) lt
            rw [dk] at ev
            simp only [ite_eq_right hz, Bool.false_eq_true, reduceIte, ev, ZMod.natCast_zmod_val]
          | true =>
            have ev := firstRow_entry A ⟨k-1,lt⟩
            rw [dk] at ev
            simp only [ite_eq_right hz, reduceIte, ev, ZMod.natCast_zmod_val]
      let prev : Nat := if k = 0 then 1 else (if pos then firstRow A else r)[k-1]!
      change r[k]! = if pos then ((firstRow A)[k]!+prev*d%251)%251
          else ((firstRow A)[k]!+251-prev*d%251)%251 at e
      change (prev : F251) = if pos then A 0 j.castSucc else B 0 j.castSucc at hp
      apply residue_eq_val
      · rw [e]
        cases pos <;> simp only [Bool.false_eq_true, reduceIte] <;> exact Nat.mod_lt _ (by decide)
      · rw [e, recurrence_j]
        cases pos with
        | false =>
          simp only [Bool.false_eq_true, reduceIte] at hp ⊢
          rw [sub_residue_cast, ea, hp, ZMod.natCast_zmod_val]
        | true =>
          simp only [reduceIte] at hp ⊢
          rw [add_residue_cast, ea, hp, ZMod.natCast_zmod_val]
  change r = firstRow B
  apply Array.ext (hr.trans (firstRow_size B).symm)
  intro k h0 h1
  have hk : k < 7 := by rwa [hr] at h0
  have h := (entry k hk).trans (firstRow_entry B ⟨k,hk⟩).symm
  rwa [getElem!_pos r k h0, getElem!_pos (firstRow B) k h1] at h

#print axioms firstRow_move_of_recurrence
end Haar319Matrix
