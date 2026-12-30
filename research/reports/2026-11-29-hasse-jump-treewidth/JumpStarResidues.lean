import JumpStarCounting
import JumpStarShared
import MathProofs.HasseJump.CountingResidueCost

/-! # Reconstructing exact counts with only input-prime residues

Erase prime proofs to obtain the old questions. Keep the original
question on receipt of a residue to recover the prime and label count.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch fours PrimeQuery Replies returned residue divFour replies_size)
open HasseJump.AnchorOrder.Arithmetic (Report reconstruct reconstruct_time)
open HasseJump.WeightedCNF (Problem SharpW1 ResiduePlan cliques_hard)

noncomputable def primeJobs (x : Input) : List PrimeQuery :=
  if x.1 < 2 then [] else tests (x.2,x.1)

theorem primeJobs_val (x : Input) : (primeJobs x).map Subtype.val = jobs x := by
  by_cases h : x.1 < 2
  · simp [primeJobs,jobs,h]
  · have hk := Nat.le_of_not_gt h
    rw [primeJobs,ite_eq_right h]
    exact tests_jobs x.2 hk

theorem pts_primeJobs {M : CostModel} : PTS M primeJobs := by
  refine (pts_jobs (M := M)).recode fun x => ?_
  rw [← primeJobs_val x,enc_list,enc_list,List.map_map]; rfl

def unpack (z : PrimeQuery × ℕ) : Report :=
  (z.1.val.1,fours.size z.1.val.2 / 2,z.2)

theorem unpack_returned (q : PrimeQuery) : unpack (returned q) = Batch.report q.val := by
  have pos := q.property.pos
  have mod : HasseJump.AnchorOrder.Arithmetic.modulus q.val.1 = q.val.1 :=
    Nat.sub_add_cancel pos
  simp only [unpack,returned,residue,Batch.report,mod]

def readPrimes (z : Input × Replies) :=
  bif decide (z.1.1 < 2) then small z.1
  else reconstruct (Batch.parameters (packet z.1),z.2.map unpack)

theorem readPrimes_eq (x : Input) :
    readPrimes (x,(primeJobs x).map returned) = answer x := by
  rw [← readCount_eq x]
  have same : ((primeJobs x).map returned).map unpack = (transcript x).map Batch.reduceLine := by
    rw [transcript,Batch.reduce_map,← primeJobs_val x]
    simp only [List.map_map,Function.comp_def,unpack_returned]
  simp only [readPrimes,same,readCount,Batch.finish]

theorem pts_unpack {M : CostModel} : PTS M unpack := by
  have q : PTS M fun z : PrimeQuery × ℕ => z.1.val := PTS.fst.recode fun _ => rfl
  have data : PTS M fun z : PrimeQuery × ℕ => z.1.val.2.val.val :=
    q.snd'.recode fun _ => rfl
  have n := (data.fst'.comp HasseJump.pts_posetCode).comp HasseJump.pts_N
  exact q.fst'.pair ((n.div (PTS.const 2)).pair PTS.snd)

theorem pt_readPrimes {M : CostModel} : PT M readPrimes := by
  have x : PTS M fun z : Input × Replies => z.1 := PTS.fst
  have data := (x.comp pts_packet).comp Batch.pts_parameters
  have reports : PTS M fun z : Input × Replies => z.2.map unpack :=
    PTS.snd.comp (PTS.map' pts_unpack)
  exact PT.branch (x.fst'.lt (PTS.const 2)) (x.comp pts_small).1
    (reconstruct_time.pre (data.pair reports)).1

#check primeJobs_val
#check readPrimes_eq
#print axioms primeJobs
#print axioms primeJobs_val
#print axioms pts_primeJobs
#print axioms unpack
#print axioms unpack_returned
#print axioms readPrimes
#print axioms readPrimes_eq
#print axioms pts_unpack
#print axioms pt_readPrimes

end JumpStar.Matrix
