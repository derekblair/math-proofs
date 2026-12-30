import MathProofs.HasseJump.CountingMail

/-! # Binary recovery on arbitrary mail

The width is computed from the source. Even if a forged input gives an
oversized quotient, we charge the actual arithmetic and the bounded scan.
Only correctness of the resulting word needs the right quotient.
-/

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param CountingEncode
open HasseJump.AnchorOrder (Batch)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

def TotalWord : Prop :=
  ∃ (read : P.base.I × Batch.Mail → List ℕ) (t : P.base.I × Batch.Mail → ℕ),
    (∀ z, r.readBits z = P.value z.1 → read z = word (P.value z.1)) ∧
    M.Runs read t ∧ FPTBound (withMail P) (fun z => t z + csize (read z))

theorem total_word (h : r.TotalMail) (source : HasWidth M P.base P.value) :
    r.TotalWord := by
  obtain ⟨⟨u,read,cost⟩,bits⟩ := h
  obtain ⟨w,⟨v,width,hv⟩,small,le⟩ := source
  obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Batch.Mail)
  obtain ⟨⟨b,emit,hb⟩,size⟩ := write_time (M := M)
  let args := fun z : P.base.I × Batch.Mail => (r.readBits z,w z.1)
  have fit : FPTBound (withMail P) (fun z => budget (args z)) :=
    sum_time bits (lift_mail (P := P) small)
  have copy : FPTBound (withMail P) (fun _ => a) := ⟨fun _ => a,0,fun _ => by simp⟩
  have prep := sum_time cost (sum_time copy (lift_mail (P := P) hv))
  refine ⟨fun z => write (args z),_,?_,M.comp (M.pair read (M.comp first width)) emit,
    sum_time (sum_time prep (CountingPosition.charge (B := withMail P) args hb fit))
      (CountingPosition.charge (B := withMail P) args size fit)⟩
  intro z hz
  dsimp only [args]
  rw [hz]
  exact write_eq _ _ (le z.1)

end HasseJump.WeightedCNF.JumpReduction
