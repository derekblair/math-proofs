import JumpStarPosition
import MathProofs.HasseJump.CountingMailWord

/-! # Caller time on every list of binary answers

Compute the same reader as in the clique reduction. The branch for at
least two colours takes residues before collecting report triples.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param
open HasseJump (BitPT)
open HasseJump.WeightedCNF (Problem SharpW1 JumpReduction cliques_hard source_width)
open HasseJump.AnchorOrder (Batch)

theorem oracle_bitPT (M : CostModel) : BitPT M (oracle M).readBits := by
  have k : PTS M fun z : Input × Batch.Mail => z.1.1 := PTS.fst.fst'
  have base : BitPT M fun z : Input × Batch.Mail => small z.1 :=
    BitPT.of_pts (PTS.fst.comp pts_small)
  have other := Batch.finish_digits ((pts_packet (M := M)).comp Batch.pts_parameters)
  change BitPT M fun z : Input × Batch.Mail =>
    bif decide (z.1.1 < 2) then small z.1
    else Batch.finish (fun x => Batch.parameters (packet x)) (z.1,z.2.map Batch.unbox)
  refine ⟨PT.branch (k.lt (PTS.const 2)) base.1 other.1,(base.2.add other.2).mono ?_⟩
  intro z
  dsimp only
  cases decide (z.1.1 < 2)
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

theorem oracle_total (M : CostModel) : (oracle M).TotalMail := by
  apply JumpReduction.total_of_bitPT (oracle M) (oracle_bitPT M)
  obtain ⟨c,e,h⟩ := polyIn_csize_clique
  refine ⟨c,e,fun x => ?_⟩
  have swap : csize x = csize (x.2,x.1) := by
    change csize x.1 + csize x.2 + 1 = csize x.2 + csize x.1 + 1
    rw [Nat.add_comm (csize x.1)]
  exact swap.le.trans (h (x.2,x.1))

/-- One reduction works for genuine exact words, padded position
answers, and the cost bound on arbitrary mail. -/
theorem sharp_mail (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, r.TotalMail ∧ r.TotalWord ∧ r.PositionCost := by
  obtain ⟨f⟩ := cliques_hard hP
  let r := (oracle M).precompose (f.trans (flipInput M))
  have h : r.TotalMail :=
    JumpReduction.total_precompose _ (oracle_total M) (f.trans (flipInput M))
  exact ⟨r,h,r.total_word h (source_width hP),r.position_cost (source_width hP)⟩

#check oracle_bitPT
#check oracle_total
#check sharp_mail
#print axioms oracle_bitPT
#print axioms oracle_total
#print axioms sharp_mail

end JumpStar.Matrix
