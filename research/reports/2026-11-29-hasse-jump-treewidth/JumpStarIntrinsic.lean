import MathProofs.HasseJump.PairProjectionHidden
import JumpStarUniform
import MathProofs.HasseJump.PairProjectionIntrinsic

/-! # Asking only for ordinary extension counts of unannotated orders

No deletion list, bound or star promise is supplied to the counter.
The parameter is the least deletion to consistently oriented stars in
the Hasse graph. It only occurs in the analysis.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseJump.PairProjection
open HasseJump.PairProjection.Intrinsic (distance strip strip_le pts_strip orders counter_iff)
open HasseJump.WeightedCNF (Problem SharpW1 sum_time)
open HasseJump.CountingEncode (word)
open HasseJump.CountingPosition (charge)

noncomputable def bareReplies (qs : List Poset) : Words :=
  qs.map fun p => word p.code.count

theorem bare_eq (qs : List Uniform) : bareReplies (qs.map strip) = replies qs := by
  simp only [bareReplies,replies,List.map_map] <;> rfl

theorem sharp_bare (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ (b : ℕ → ℕ) (ask : P.base.I → List Poset) (read : P.base.I × Words → List ℕ)
      (t : P.base.I → ℕ) (u : P.base.I × Words → ℕ),
      (∀ x, (ask x).length ≤ b (P.base.param x) ∧
        ∀ p ∈ ask x, distance p ≤ (b (P.base.param x))^2+1) ∧
      (∀ x, read (x,bareReplies (ask x)) = word (P.value x)) ∧
      M.Runs ask t ∧ M.Runs read u ∧
      FPTBound P.base fun x => t x + u (x,bareReplies (ask x)) +
        csize (ask x) + csize (bareReplies (ask x)) + csize (word (P.value x)) := by
  obtain ⟨b,ask,read,t,u,params,correct,make,decode,cost⟩ := sharp_plain M P hP
  have input : FPTBound P.base fun x => csize (ask x) := by
    obtain ⟨g,d,lim⟩ := cost
    refine ⟨g,d,fun x => ?_⟩
    have := lim x
    omega
  obtain ⟨⟨v,erase,time⟩,size⟩ := PTS.map' (pts_strip (M := M))
  obtain ⟨g,d,lim⟩ := sum_time cost (charge (B := P.base) ask (time.add size) input)
  refine ⟨b,fun x => (ask x).map strip,read,_,u,?_,?_,M.comp make erase,decode,g,d,fun x => ?_⟩
  · intro x
    refine ⟨by rw [List.length_map]; exact (params x).1,?_⟩
    intro p m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact (strip_le q).trans ((params x).2 q hq)
  · intro x
    rw [bare_eq]
    exact correct x
  · apply le_trans _ (lim x)
    change t x + v (ask x) + u (x,bareReplies ((ask x).map strip)) +
      csize ((ask x).map strip) + csize (bareReplies ((ask x).map strip)) + csize (word (P.value x)) ≤
      t x + u (x,replies (ask x)) + csize (ask x) + csize (replies (ask x)) +
        csize (word (P.value x)) + (v (ask x) + csize ((ask x).map strip))
    rw [bare_eq]
    omega

theorem sharp_of_intrinsic {M : CostModel}
    (h : FPTComputable M orders (fun p => p.code.count))
    (P : Problem) (hP : SharpW1 M P) : FPTComputable M P.base P.value :=
  sharp_of_uniform (counter_iff.mp h) P hP

theorem sharp_of_hidden {M : CostModel}
    (h : FPTComputable M Hidden.orders Hidden.count)
    (P : Problem) (hP : SharpW1 M P) : FPTComputable M P.base P.value :=
  sharp_of_intrinsic (Hidden.counter_iff.mp h) P hP

end JumpStar.Matrix
