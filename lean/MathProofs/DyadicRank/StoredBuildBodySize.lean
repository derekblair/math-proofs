import MathProofs.DyadicRank.StoredBuildBody

/-! Exact allowances from the constructors. Each auxiliary
reference costs two gates even though its source is already live. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula
variable {I : Type} {n : ℕ}

theorem leaf_small (x : I) : Small 2 (.leaf x) := ⟨True.intro,le_rfl⟩

theorem expand_small (s t : Finset (Fin n)) (p j R : ℕ) :
    Small (1+R^j*((1+s.card*(2+(1+j*(2+1))+1+1))+
      (1+t.card*(2+(1+j*(2+1))+1+1))+1+1)) (expand s t p j R) := by
  rw [← tuples_length R j,expand]
  refine collect_small _ _ (fun _ => Small.times (addAll_small _ (fun _ => ?_))
    (addAll_small _ (fun _ => ?_)))
  · exact Small.times (leaf_small _) (mulAll_small _ (fun _ => leaf_small _))
  · exact Small.times (leaf_small _) (mulAll_small _ (fun _ => leaf_small _))

theorem direct_small (s t : Finset (Fin n)) (p j R : ℕ) :
    Small (1+s.card*(1+t.card*(2+2+1+(1+j*(1+R*(2+2+1+1)+1))+1+1)+1))
      (direct s t p j R) := by
  unfold direct
  exact addAll_small _ fun _ => addAll_small _ fun _ =>
    Small.times (Small.times (leaf_small _) (leaf_small _))
      (mulAll_small _ fun _ => addAll_small _ fun _ => Small.times (leaf_small _) (leaf_small _))

end DyadicRank.StoredBuild
