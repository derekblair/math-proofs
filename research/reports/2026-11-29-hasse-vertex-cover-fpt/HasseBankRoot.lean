import HasseBankReturn

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMGenericMinors CoMoMRecursiveEvaluator Reg Arith Routines Odometer
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem rootBankFrame (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :
    BankFrame (width I - 1) (fun _ : Slot (Points.order I j) => 1) (Points.roundP I j)
      (marked (full (countedRoot I j t rest out))) := by
  let w := width I - 1
  have hi : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
  unfold Points.interpWidth at hi
  have hw : width I = w+1 := by unfold w; omega
  have len : (Points.order I j).length = (Exec.core I).length := Points.pick_length I j
  have size : HasseFixedCoreCount.bound (Points.order I j) = 2*(Exec.core I).length+2 := by
    unfold HasseFixedCoreCount.bound
    rw [len]
  let v := marked (full (countedRoot I j t rest out))
  have ready : CallReady v w (Points.roundP I j) := by
    refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rw [← hw]; rfl
    · rw [rootDim,unary_succ]; rfl
    · rw [← hw]; rfl
  refine ⟨ready,⟨rfl,?_,ready.count,?_⟩,?_,?_,rfl,rfl,rfl,rfl,?_⟩
  · rw [size]; rfl
  · intro i lo up
    have cases' : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · funext x
    cases x with
    | pw => exact ready.width.symm
    | work i =>
      by_cases h : i = 1 ∨ i = 2
      · rcases h with rfl|rfl <;> rfl
      · simp only [offsetState]
        split_ifs <;> first | rfl | tauto
    | _ => rfl
  · unfold Slot
    rw [size]
    rfl
  · intro i
    refine ⟨?_,(rootRange I j w hw i).2⟩
    have hh := Finset.card_le_univ (Exec.core I).toFinset
    rw [List.toFinset_card_of_nodup (core_nodup I),vertex_card] at hh
    have big : 8*(I.n+1)^3 ≤ width I :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _
        (show 0 < Reader.scale (Exec.core I).length by unfold Reader.scale; omega)) _)
    have bound : types (Points.order I j).length * HasseFixedCoreCount.bound (Points.order I j) ≤ w := by
      rw [size,len]
      refine le_trans (b := types I.n * (2*I.n+2)) (by unfold types; gcongr) ?_
      unfold types
      nlinarith
    have pow : (w : ℤ) < 2^w := by exact_mod_cast w.lt_two_pow_self
    have low : 0 ≤ Points.roundP I j i := by unfold Points.roundP; positivity
    rw [← Nat.cast_mul]
    change -(2:ℤ)^w + _ ≤ _
    omega

inductive BankSeed (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :
    FrameInv (Slot (Points.order I j))
  | start : BankSeed I j t rest out (types (Points.order I j).length)
      (perturb (Points.roundD I j) (Points.roundB I j) t) (fun _ => 1)
      (Points.roundP I j) (marked (full (countedRoot I j t rest out)))

/-- It suffices to finish the reachable positive frames from their full
initial banks, within a monotone budget for each sample. -/
noncomputable def positiveOfBanks (finish : Flow Reg) (time : Input → ℕ) (multiplier : ℕ → ℕ)
    (degree : ℕ) (prim : Nat.Primrec multiplier)
    (bound : ∀ I k, hasCoverAtMost I k →
      time I ≤ multiplier k * ((encodeInput I).length+1)^degree)
    (solve : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
      ∀ t ∈ Reader.retained I, ∀ rest out,
      let M := HasseFixedCoreCount.bound (Points.order I j)
      let w := width I - 1
      ∃ cost : ℕ → ℕ, Monotone cost ∧ cost (types (Points.order I j).length)+3 ≤ time I ∧
        ∀ r D m P s, BankReach (BankSeed I j t rest out) w (r+1) D m P s →
          0 < P (CoMoMActualStep.active (Alphabet r)) →
          ∃ n, descentCost w (cost r) r + 4*w+8 +
              bankTime M (List.ofFn m).sum w (cost r) r n ≤ cost (r+1) ∧
            ThenLoop (bankHandlers finish) finish
              (filled (scalarStore s m D P w) m (CoMoMActualStep.inactiveD D) (subTarget P) w ((M+1)^r))
              (answerWord (down s w P) w (Exec.point (r+1) D m P).num) n) :
    PositiveSolver := by
  apply positiveOfReturns (bankHandlers finish) time multiplier degree prim bound
  intro I j hj hv ho t ht rest out
  obtain ⟨cost,mono,le,step⟩ := solve I j hj hv ho t ht rest out
  refine ⟨BankReach (BankSeed I j t rest out) (width I - 1),cost,
    bankReturnLaw (by unfold HasseFixedCoreCount.bound; omega) finish cost mono ?_ step,
    le,.root .start⟩
  intro d A l q v h
  cases h
  exact rootBankFrame I j t rest out

end HasseCounting.Stack.SampleSweep
