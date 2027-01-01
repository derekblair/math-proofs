import HasseInitialBank

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Records Odometer CoMoMRecursiveEvaluator CoMoMContraction CoMoMSquareSystem
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r : ℕ} {a : Alphabet r → ℕ}

theorem bankPrefix (j : ℕ) :
    a ∈ bankOrder M r j ↔ deg a ≤ M ∧ ∃ i < j, roundOffset M r i = a := by
  induction j with
  | zero => simp [bankOrder]
  | succ j ih =>
    rw [bankOrder]
    by_cases h : deg (roundOffset M r j) ≤ M
    · rw [ite_eq_left h,List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨hd,i,hi,e⟩)
        · exact ⟨h,j,by omega,rfl⟩
        · exact ⟨hd,i,by omega,e⟩
      · rintro ⟨hd,i,hi,e⟩
        by_cases he : i = j
        · exact .inl (he ▸ e.symm)
        · exact .inr ⟨hd,i,by omega,e⟩
    · rw [ite_eq_right h,ih]
      apply and_congr_right
      intro hd
      constructor
      · rintro ⟨i,hi,e⟩
        exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        have ne : i ≠ j := by rintro rfl; rw [e] at h; contradiction
        exact ⟨i,by omega,e⟩

theorem bankUnique (j : ℕ) (hj : j ≤ (M+1)^r) : (bankOrder M r j).Nodup := by
  induction j with
  | zero => simp [bankOrder]
  | succ j ih =>
    rw [bankOrder]
    split
    · refine List.nodup_cons.mpr ⟨?_,ih (by omega)⟩
      intro bad
      obtain ⟨_,i,hi,e⟩ := (bankPrefix j).mp bad
      have eq := congrArg digitsOf e
      rw [roundDigits,roundDigits] at eq
      exact hi.ne (visits_injective (by omega : i < (M+1)^r) hj eq)
    · exact ih (by omega)

theorem bankComplete : a ∈ bankOrder M r ((M+1)^r) ↔ deg a ≤ M := by
  rw [bankPrefix]
  refine and_iff_left_of_imp ?_
  intro ha
  have hd : Digits (M+1) r (digitsOf a) := by
    refine ⟨List.length_ofFn,fun d hd => ?_⟩
    simp only [digitsOf,List.mem_ofFn] at hd
    obtain ⟨i,rfl⟩ := hd
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)).trans ha)
  obtain ⟨j,hj,e⟩ := (visits (pow_pos (Nat.succ_pos M) r) _).mp hd
  refine ⟨j,hj,?_⟩
  funext i
  change tuple M r j = digitsOf a at e
  simp [roundOffset,vector,e,digitsOf]

theorem readInitial (m : Fin M → ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (p : Alphabet r → ℤ) (u : Unknown (Alphabet r) (Fin M))
    {s : Store Reg} {W : ℕ} {older : List ℤ}
    (h : BlockReady false s M W ((bankOrder M r ((M+1)^r)).idxOf u.2.val) u.1.val
      (bankValues (initialCell m (CoMoMActualStep.inactiveD D) p) (bankOrder M r ((M+1)^r))) older) :
    let i := (bankOrder M r ((M+1)^r)).idxOf u.2.val
    RunsLE (.seq cellIndex (readFlow (cellsOn false))) s
      (s[work 27 ↦ List.nil][total ↦ enc W
        (Exec.read (Exec.run D m p (Exec.point r (CoMoMActualStep.inactiveD D)) 0) u).num ++ s total])
      (Layout.mulUCost i M + readCost (i*M+u.1.val) W) := by
  have ha : deg u.2.val ≤ M := by simpa using u.2.property
  simp only [Exec.run,Exec.read_freeze]
  exact readRanked _ _ _ (bankComplete.mpr ha) u.1 h

end HasseCounting.Stack.SampleSweep
