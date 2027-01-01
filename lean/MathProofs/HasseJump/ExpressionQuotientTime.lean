import MathProofs.HasseJump.ExpressionQuotientClasses
import MathProofs.HasseJump.CertificateCost

/-! # Building the class indices and the restricted order in polynomial time

The two lists of comparisons at a vertex are computed from the input
matrix. Representatives and class indices are computed by list scans.
-/

namespace HasseJump.Clique.Search.Profiles
open HasseTreedepth Param

variable {M : CostModel}

theorem pts_profile : PTS M fun q : Poset × ℕ => profile q.1 q.2 := by
  have p : PTS M fun q : Poset × ℕ => q.1.code := PTS.fst.comp pts_posetCode
  have xs := PTS.range' (p.comp pts_N)
  have rows : PTS M fun q : (Poset × ℕ) × ℕ => rowsOf q.1.1.code.lt :=
    pts_up (p.comp pts_rowsOf)
  exact (PTS.map₂ (F := fun (q : Poset × ℕ) j => entry (rowsOf q.1.code.lt) q.2 j)
    xs (pts_entry rows PTS.fst.snd' PTS.snd)).pair
    (PTS.map₂ (F := fun (q : Poset × ℕ) j => entry (rowsOf q.1.code.lt) j q.2)
      xs (pts_entry rows PTS.snd PTS.fst.snd'))

theorem pts_leader : PTS M fun q : Poset × ℕ => leader q.1 q.2 := by
  have a : PTS M fun q : (Poset × ℕ) × ℕ => profile q.1.1 q.2 :=
    (PTS.fst.fst'.pair PTS.snd).comp pts_profile
  have b : PTS M fun q : (Poset × ℕ) × ℕ => profile q.1.1 q.1.2 := pts_up pts_profile
  have t := (pts_eqB a.fst' b.fst').and' (pts_eqB a.snd' b.snd')
  have l := PTS.filter₂ (P := fun (q : Poset × ℕ) j =>
    same (profile q.1 j) (profile q.1 q.2))
    (PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N)) t
  exact PTS.getD' l (PTS.const 0) 0

theorem pts_roots : PTS M roots :=
  PTS.filter₂ (P := fun (p : Poset) i => decide (leader p i = i))
    (PTS.range' (pts_posetCode.comp pts_N)) (PTS.eq' pts_leader PTS.snd)

theorem pts_labels : PTS M labels :=
  PTS.map₂ (F := fun (p : Poset) i => (roots p).idxOf (leader p i))
    (PTS.range' (pts_posetCode.comp pts_N)) (Certificate.pts_idx (pts_up pts_roots) pts_leader)

def cell (p : Poset) (i j : ℕ) :=
  entry (rowsOf p.code.lt) ((roots p).getD i 0) ((roots p).getD j 0)

theorem cell_eq (p : Poset) (i j : Fin (quotient p).code.N) :
    (quotient p).code.lt i j = cell p i.val j.val :=
  (getD_rowsOf p.code.lt (embed p i) (embed p j)).symm

theorem pts_quotient : PTS M quotient := by
  have t : PTS M fun q : Poset × ℕ × ℕ => cell q.1 q.2.1 q.2.2 :=
    pts_entry (pts_up (pts_posetCode.comp pts_rowsOf))
      (PTS.getD' (pts_up pts_roots) PTS.snd.fst' 0)
      (PTS.getD' (pts_up pts_roots) PTS.snd.snd' 0)
  have rows : PTS M fun p => Param.matrixOf (List.range (roots p).length) (cell p) :=
    PTS.matrixOf (rel := fun q : Poset × ℕ × ℕ => cell q.1 q.2.1 q.2.2)
      (PTS.range' (PTS.length' pts_roots)) t.1
  refine rows.recode fun p => ?_
  change enc ((quotient p).code.N,rowsOf (quotient p).code.lt) =
    enc (Param.matrixOf (List.range (quotient p).code.N) (cell p))
  rw [rowsOf_eq_range _ (cell p) (cell_eq p),Param.matrixOf,List.length_range]

end HasseJump.Clique.Search.Profiles
