import JumpStarReduction
import MathProofs.HasseJump.AnchorWindowCost
import MathProofs.HasseJump.AnchorTranscript

/-! # Cost of the exact reduction outside the oracle

Both runs are unconditional. The second time is measured on an input
with one exact answer per question, in the order of the first run.
No time bound for obtaining those answers is asserted here.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch fours)

noncomputable def jobs (x : Input) : List Batch.Tagged :=
  if x.1 < 2 then [] else Batch.requests (packet x)

noncomputable def transcript (x : Input) : Batch.Transcript :=
  (jobs x).map Batch.answered

def readCount (z : Input × Batch.Transcript) :=
  bif decide (z.1.1 < 2) then small z.1
  else Batch.finish (fun x => Batch.parameters (packet x)) z

theorem readCount_eq (x : Input) : readCount (x,transcript x) = answer x := by
  rw [← run_eq x]
  by_cases h : x.1 < 2
  · simp only [readCount,run,decide_eq_true h,Bool.cond_true]
  · simp only [readCount,run,decide_eq_false h,Bool.cond_false,Batch.finish,
      transcript,jobs,ite_eq_right h,Batch.reduce_map,Batch.solve,Batch.reports]

theorem jobs_length (x : Input) :
    (jobs x).length = if x.1 < 2 then 0 else x.1 := by
  unfold jobs
  split_ifs
  · rfl
  · rw [Batch.requests,List.length_map,List.length_range]; rfl

theorem jobs_param (x : Input) (q : Batch.Tagged) (m : q ∈ jobs x) :
    fours.param q.2 = 2*(x.1^2+1) := by
  obtain ⟨k,g⟩ := x
  by_cases hk : k < 2
  · simp [jobs,hk] at m
  · have h := Nat.le_of_not_gt hk
    rw [jobs,ite_eq_right hk,packet_eq g h] at m
    exact (Batch.request_param m).trans (congrArg (2 * ·) (anchors g h))

variable {M : CostModel}

theorem pts_jobs : PTS M jobs :=
  PTS.ite (PTS.lt PTS.fst (PTS.const 2)) (PTS.const [])
    ((pts_packet (M := M)).comp Batch.pts_requests)

theorem readCount_time :
    ∃ t, M.Runs readCount t ∧ PolyIn (fun x => t (x,transcript x)) csize := by
  have k : PTS M fun q : Input => q.1 := PTS.fst
  obtain ⟨a,first⟩ := M.fst (α := Input) (β := Batch.Transcript)
  obtain ⟨b,test,pb⟩ := k.lt (PTS.const 2)
  obtain ⟨c,easy,pc⟩ := (pts_small (M := M)).1
  obtain ⟨d,decode,pd⟩ := Batch.finish_time
    ((pts_packet (M := M)).comp Batch.pts_parameters) (pts_jobs (M := M)).2
  exact ⟨_,M.branch (M.comp first test) (M.comp first easy) decode,
    (((PolyIn.const a).add pb).add ((PolyIn.const a).add pc)).add pd⟩

/-- Polynomial time in n+k for the two runs combined, and polynomial
total question size. The output is the ordinary, unordered count. -/
theorem countReduction (M : CostModel) :
    ∃ u v, M.Runs jobs u ∧ M.Runs readCount v ∧
      PolyIn (fun x => u x + v (x,transcript x) + csize (jobs x)) (fun x => x.2.m+x.1) ∧
      ∀ x, readCount (x,transcript x) = answer x := by
  obtain ⟨⟨u,make,pu⟩,size⟩ := pts_jobs (M := M)
  obtain ⟨v,finish,pv⟩ := readCount_time (M := M)
  have code : PolyIn (fun x : Input => csize x) (fun x => x.2.m+x.1) := by
    have swap (x : Input) : csize x = csize (x.2,x.1) := by
      change csize x.1 + csize x.2 + 1 = csize x.2 + csize x.1 + 1
      rw [Nat.add_comm (csize x.1)]
    obtain ⟨c,e,h⟩ := polyIn_csize_clique
    exact ⟨c,e,fun x => (swap x).le.trans (h (x.2,x.1))⟩
  exact ⟨u,v,make,finish,PolyIn.comp (f := id) ((pu.add pv).add size) code,readCount_eq⟩

#check countReduction
#print axioms jobs
#print axioms transcript
#print axioms readCount
#print axioms readCount_eq
#print axioms jobs_length
#print axioms jobs_param
#print axioms pts_jobs
#print axioms readCount_time
#print axioms countReduction

end JumpStar.Matrix
