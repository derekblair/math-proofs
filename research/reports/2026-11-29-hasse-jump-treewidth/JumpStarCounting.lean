import MathProofs.HasseJump.PairProjectionReduction
import JumpStarTranscript
import JumpStarDecision
import MathProofs.HasseJump.ClauseReduction
import MathProofs.HasseJump.CountingBinaryRun

/-! # From the bounded-width counting class to minimum-jump extensions

Joint check with PR #194. The source uses the size convention of Clique
in PR #191. The matrix procedure takes the same fields in reverse order.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.WeightedCNF (Problem Parsimonious SharpW1 cliques cliques_hard
  JumpReduction pull_count)
open HasseJump.AnchorOrder (Batch fours countFour)

noncomputable def counts : Problem where
  base := { I := Input, size := fun q => q.2.m + q.1, param := Prod.fst }
  value := answer

noncomputable def flipInput (M : CostModel) : Parsimonious M cliques counts := by
  have swap : PTS M fun x : GraphCode × ℕ => (x.2,x.1) := PTS.snd.pair PTS.fst
  exact Parsimonious.ofMap (P := cliques) (Q := counts)
    (fun x : GraphCode × ℕ => (x.2,x.1)) (fun _ => rfl)
    (FPTComputable.of_pt swap.1 polyIn_csize_clique) id (fun _ => le_rfl)
    ⟨fun _ => 1,1,fun x => by
      change x.1.m+x.2 ≤ 1*(x.1.m+x.2+1)^1
      simp⟩

noncomputable def oracle (M : CostModel) : JumpReduction M counts where
  ask := jobs
  read := readCount
  correct := readCount_eq
  bound := id
  calls x := by
    erw [jobs_length]
    change (if x.1 < 2 then 0 else x.1) ≤ x.1
    split <;> omega
  deletions x q h := (jobs_param x q h).le
  cost := by
    obtain ⟨t,u,make,read,⟨c,e,h⟩,_⟩ := countReduction M
    exact ⟨t,u,make,read,fun _ => c,e,h⟩

/-- No assumption about the existence of an efficient counter. -/
theorem sharp_hard (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    Nonempty (JumpReduction M P) := by
  obtain ⟨f⟩ := cliques_hard hP
  exact ⟨(oracle M).precompose (f.trans (flipInput M))⟩

/-- The full answers have bounded total bit length before any counter is
assumed. With a counter, execute that same reduction through its transcript. -/
theorem sharp_transcript (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P,
      FPTBound P.base (fun x => ((r.ask x).map fun q => (countFour q.2).size).sum) ∧
      (FPTComputable M fours countFour →
        (FPTComputable M P.base fun x => (r.ask x).map Batch.answered) ∧
        FPTComputable M P.base P.value) := by
  obtain ⟨r⟩ := sharp_hard M P hP
  exact ⟨r,r.answer_bits,fun h => ⟨r.transcript h,r.fpt h⟩⟩

/-- The caller can receive full answers in binary and pay for the entire
tagged list and the decoding run without a time hypothesis on the oracle. -/
theorem sharp_binary (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, r.BinaryCost ∧
      ∀ x, r.readBits (x,(r.ask x).map Batch.bits) = P.value x := by
  obtain ⟨r⟩ := sharp_hard M P hP
  exact ⟨r,r.binary_cost,r.readBits_eq⟩

/-- The space bound holds before choosing a counter. A counter that
returns just the binary word then suffices to run the whole reduction. -/
theorem sharp_binary_run (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, r.BinaryCost ∧
      (∀ x, csize ((r.ask x).map Batch.bits) ≤ 2 * csize (r.ask x)) ∧
      (FPTComputable M fours Batch.binaryAnswer →
        (FPTComputable M P.base fun x => (r.ask x).map Batch.bits) ∧
        FPTComputable M P.base P.value) := by
  obtain ⟨r⟩ := sharp_hard M P hP
  exact ⟨r,r.binary_cost,fun x => Batch.mail_size (r.ask x),
    fun h => ⟨r.binary_transcript h,r.fpt_of_binary h⟩⟩

theorem sharp_of_four {M : CostModel} (h : FPTComputable M fours countFour)
    (P : Problem) (hP : SharpW1 M P) : FPTComputable M P.base P.value := by
  obtain ⟨f⟩ := cliques_hard hP
  apply pull_count (f.trans (flipInput M))
  obtain ⟨t,run,a,e,b⟩ := clique_fpt h
  exact ⟨t,run,a,e,fun x => (b x).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right x.2.m x.1)) e))⟩

theorem sharp_of_five {M : CostModel}
    (h : FPTComputable M HasseJump.Modulator.forests HasseJump.Modulator.countTarget)
    (P : Problem) (hP : SharpW1 M P) : FPTComputable M P.base P.value :=
  sharp_of_four (four_of_five h) P hP

/-- A counter for ordinary extensions after a supplied deletion to
uniformly oriented stars suffices for every source in the class. -/
theorem sharp_of_uniform {M : CostModel}
    (h : FPTComputable M HasseJump.PairProjection.stars HasseJump.PairProjection.countStars)
    (P : Problem) (hP : SharpW1 M P) : FPTComputable M P.base P.value :=
  sharp_of_four (HasseJump.PairProjection.equivalent.mpr h) P hP

#check sharp_of_uniform
#print axioms sharp_of_uniform
#check sharp_hard
#check sharp_transcript
#check sharp_binary
#check sharp_binary_run
#check sharp_of_four
#check sharp_of_five
#print axioms counts
#print axioms flipInput
#print axioms oracle
#print axioms sharp_hard
#print axioms sharp_transcript
#print axioms sharp_binary
#print axioms sharp_binary_run
#print axioms sharp_of_four
#print axioms sharp_of_five

end JumpStar.Matrix
