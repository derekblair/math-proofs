import MathProofs.HasseJump.CountingPairCost

/-! # A fully charged reduction without repeated order digits

Apply the transformation to any counting caller. Clip before examining
the question list so even machine-value callers with huge positions
pay only their already established source allowance.
-/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param CountingPosition CountingPosition.Flat CountingPosition.Paired

variable {M : CostModel} {P : Problem} {qs : P.base.I → List target.I}

private theorem compute {A : Type} [Code A] (r : WordTable M P target qs)
    {f : List Question → A} (p : PTS M f) :
    FPTComputable M P.base (fun x => f (qs x)) ∧
      FPTBound P.base (fun x => csize (f (qs x))) := by
  obtain ⟨_,prepare,ht⟩ := r.1
  obtain ⟨_,run,hv⟩ := p.1
  have time := charge (B := P.base) qs hv r.2.1
  exact ⟨⟨_,M.comp prepare run,sum_time ht time⟩,charge (B := P.base) qs p.2 r.2.1⟩

theorem WordTable.distinct_positions (r : WordTable M P target qs) :
    WordTable M P target (fun x => bank (qs x)) := by
  obtain ⟨make,sz⟩ := compute r pts_bank
  obtain ⟨instructions,space⟩ := compute r pts_plan
  obtain ⟨b,param⟩ := r.2.2.1
  obtain ⟨f,d,size⟩ := r.2.2.2.1
  obtain ⟨read,_,correct,finish,hr⟩ := r.2.2.2.2
  obtain ⟨v,decode,time⟩ := WordTable.recover scatter_time instructions space finish hr
  refine ⟨make,sz,⟨b,fun x q h => param x q (bank_mem h).1⟩,
    ⟨f,d,fun x q h => size x q (bank_mem h).1⟩,_,v,?_,decode,time⟩
  intro x
  exact (congrArg (fun ys => read (x,ys)) (scatter_correct (qs x))).trans (correct x)

/-- The retained questions are original input occurrences even when
the initial caller has no charge on the full written list. -/
theorem CallTable.distinct_positions (r : CallTable M P target qs) :
    WordTable M P target (fun x => bank (qs x)) := by
  have eq : (fun x => bank ((qs x).map clip)) = (fun x => bank (qs x)) :=
    funext fun x => bank_clip (qs x)
  rw [← eq]
  exact r.normalize.distinct_positions

theorem CallTable.distinct_iff :
    (∃ xs, CallTable M P target xs) ↔
      ∃ xs, WordTable M P target xs ∧ ∀ x,
        ((xs x).map key).Nodup ∧ ∀ q ∈ xs x, relevant q = true := by
  constructor
  · rintro ⟨xs,r⟩
    refine ⟨_,r.distinct_positions,fun x => ⟨bank_nodup _,fun q h => ?_⟩⟩
    exact decide_eq_true (bank_mem h).2
  · rintro ⟨xs,r,_⟩
    exact ⟨xs,r.calls⟩

end HasseJump.WeightedCNF
