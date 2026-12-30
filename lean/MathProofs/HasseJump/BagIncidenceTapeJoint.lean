import MathProofs.HasseJump.BagIncidenceTapeResult

/-! # Joint optimum from a height-two decision procedure

The parameter of the decision procedure is the queried budget. In
particular, the cost hypothesis also applies on unsuccessful trials.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Writer
open HasseTreedepth Param BagTree Transfer.Traversal

def joint (d : Question → Bool) (P : Poset) : Solution :=
  (jumpResult P,guess P.code,recover d P)

variable {d : Question → Bool} {M : CostModel} {b : ℕ → ℕ} {t : Question → ℕ}

theorem joint_spec (ok : Correct d) (P : Poset) :
    let s := joint d P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧ s.2.2.2.length = 2*P.code.N+1 ∧
      ∀ a : Solution, solutionBit P a = true → s.1.1 ≤ a.1.1 ∧ s.2.2.1 ≤ a.2.2.1 := by
  obtain ⟨eq,len,measured,T,read,valid⟩ := recover_spec ok P
  have hi := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have pass : solutionBit P (joint d P) = true := by
    rw [solutionBit,Bool.and_eq_true,reportBit_iff]
    exact ⟨jumpResult_checked P,⟨measured,T,(readFin_iff _ T).mp read,valid⟩,
      ⟨(guess_spec P).1.trans eq.ge,eq.le.trans hi,len.le⟩,rfl⟩
  refine ⟨?_,rfl,eq,len,fun a ha => ⟨(solutionBit_bounds P ha).1,
    eq.le.trans (solutionBit_bounds P ha).2.2⟩⟩
  rw [verdict_eq,pass]
  have same : (joint d P).1.1 = (solution P).1.1 := rfl
  rw [decide_eq_true same] <;> rfl

theorem joint_time (ok : Correct d) (mono : Monotone b)
    (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    ∃ time, M.Runs (joint d) time ∧ PolyIn time (fun P =>
      Q (universeIndex (treewidth (HasseAdj P.code.rel))) +
      (b (treewidth (HasseAdj P.code.rel)) + P.code.N)) := by
  obtain ⟨u,C,e,left,hu⟩ := jumpResult_time M
  obtain ⟨v,search,hv⟩ := guess_time M
  obtain ⟨z,right,hz⟩ := recover_time ok mono run cost
  let R := fun P : Poset => Q (universeIndex (treewidth (HasseAdj P.code.rel)))
  let s := fun P : Poset => R P + (b (treewidth (HasseAdj P.code.rel)) + P.code.N)
  have self : PolyIn s s := PolyIn.self
  have n : PolyIn (fun P => P.code.N) s := self.mono fun P => by unfold s; omega
  have r : PolyIn R s := self.mono fun _ => Nat.le_add_right _ _
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have product := (r.add (PolyIn.const 1)).mul (n.add (PolyIn.const 1))
  have power : PolyIn (fun i : ℕ => C * i^e) id :=
    ⟨C,e,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) _)⟩
  have l : PolyIn u s := (PolyIn.comp
    (f := fun P => (R P + 1)*(P.code.N+1)) power product).mono hu
  have g : PolyIn v s := by
    refine PolyIn.comp (f := fun P : Poset => P) hv (((r.add r).add order).mono fun P => ?_)
    exact Nat.add_le_add_right (Nat.add_le_add (guess_budget P).2.1 (guess_budget P).2.2) _
  have a : PolyIn z s := PolyIn.comp (f := fun P : Poset => P) hz
    (self.mono fun _ => Nat.le_add_left _ _)
  exact ⟨_,M.pair left (M.pair search right),l.add (g.add a)⟩

theorem fpt_joint (ok : Correct d) (mono : Monotone b)
    (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    FPTComputable M jumpProblem (joint d) := by
  obtain ⟨u,h,C,e,bound⟩ := joint_time ok mono run cost
  let f := fun w => Q (universeIndex w) + b w + 1
  refine ⟨u,h,fun w => C * (f w)^e,e,fun P => ?_⟩
  let w := treewidth (HasseAdj P.code.rel)
  have le : Q (universeIndex w) + (b w + P.code.N) + 1 ≤ f w * (P.code.N+1) := by
    unfold f
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  have total := (bound P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le e))
  simpa only [jumpProblem,w,mul_pow,Nat.mul_assoc] using total

/-- The parameter is the trial budget. In particular a negative answer
must be affordable without knowing the true width of the question. -/
def decision : ParamProblem where
  I := Question
  size := csize
  param := Prod.fst
  Yes q := TreewidthLE (HasseAdj q.2.val.code.rel) q.1

/-- The parameter factor in an ordinary FPT decision bound need not be
monotone or computable. Its partial sums are used only in the proof. -/
theorem from_decision (h : FPT M decision) :
    ∃ solve : Poset → Solution, FPTComputable M jumpProblem solve ∧
      ∀ P, verdict P (solve P) = (true,true) ∧
        (solve P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
        (solve P).2.2.2.length = 2*P.code.N+1 ∧
        ∀ a : Solution, solutionBit P a = true →
          (solve P).1.1 ≤ a.1.1 ∧ (solve P).2.2.1 ≤ a.2.2.1 := by
  obtain ⟨d,valid,t,run,f,e,lim⟩ := h
  have ok : Correct d := fun k _ q => valid (k,q)
  have mono : Monotone (Param.sup f) := by
    intro i j le
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ le))
  have fee : PolyIn t (fun q : Question => Param.sup f q.1 + csize q) := by
    refine ⟨1,e+1,fun q => ?_⟩
    dsimp only
    rw [one_mul,pow_succ',Nat.add_assoc]
    refine (lim q).trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left ?_ _))
    · exact (Param.le_sup f (le_refl q.1)).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _
  refine ⟨joint d,fpt_joint ok mono run fee,fun P => ?_⟩
  obtain ⟨pass,_,width,length,best⟩ := joint_spec ok P
  exact ⟨pass,width,length,best⟩

end HasseJump.Frontier.Exact.Incidence.Coded.Writer
