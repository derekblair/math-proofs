import MathProofs.HasseJump.SixCycleCost
import MathProofs.HasseJump.SixCycleDecode
import MathProofs.HasseJump.CertificateCost

/-! # Cost of extracting the feedback vertex set from an optimal list -/

namespace HasseJump.SixCycle
open Finset HasseTreedepth Param URMTreewidth

variable {M : CostModel} {solve : ShortOrder → List ℕ}

/-- The target solver may return any one optimum, with no value field. -/
def ReturnsOptimal (solve : ShortOrder → List ℕ) : Prop :=
  ∀ q : ShortOrder, ∃ l ∈ minJumpExts (R := q.val.code.rel) univ, solve q = l.map Fin.val

def extract (solve : ShortOrder → List ℕ) (x : Instance) :=
  deletions x.n (solve x.reduce)

theorem extract_correct (ok : ReturnsOptimal solve) (x : Instance) :
    Modulator.ValidList x.n (extract solve x) ∧
    IsInducedDAG x.graph (univ \ deletionSet x.n (extract solve x)) ∧
    (extract solve x).length = feedback x := by
  obtain ⟨l,hl,eq⟩ := ok x.reduce
  unfold extract
  rw [eq]
  exact ⟨valid_deletions _ _,x.recover hl⟩

theorem pts_deletions : PTS M fun q : Raw × List ℕ => deletions q.1.1 q.2 := by
  have w : PTS M fun q : (Raw × List ℕ) × ℕ => q.1.2 := PTS.fst.snd'
  have i : PTS M fun q : (Raw × List ℕ) × ℕ => 2*q.2 := (PTS.const 2).mul PTS.snd
  have lo := Certificate.pts_idx w i
  have hi := Certificate.pts_idx w (i.add (PTS.const 1))
  exact PTS.filter₂ (P := fun (q : Raw × List ℕ) (v : ℕ) =>
    !decide (q.2.idxOf (2*v) + 1 = q.2.idxOf (2*v+1)))
    (PTS.range' PTS.fst.fst') (PTS.eq' (lo.add (PTS.const 1)) hi).not'

theorem order_size_bound (ok : ReturnsOptimal solve) :
    PolyIn (fun x : Instance => csize (x.raw,solve x.reduce)) Instance.n := by
  have entries : PolyIn (fun q : ShortOrder => csize (solve q)) (fun q => q.val.code.N) := by
    refine ⟨1,2,fun q => ?_⟩
    obtain ⟨l,hl,eq⟩ := ok q
    have bd : ∀ i ∈ solve q, i < q.val.code.N := by
      intro i hi
      rw [eq] at hi
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
      exact v.isLt
    have len : (solve q).length = q.val.code.N := by
      rw [eq,List.length_map,length_isExt' (mem_exts.mp (mem_minJumpExts.mp hl).1),
        card_univ,Fintype.card_fin]
    refine (csize_le_of_entries bd).trans ?_
    rw [len]
    nlinarith
  have sz : PolyIn (fun x : Instance => x.reduce.val.code.N) Instance.n := ⟨4,2,output_size⟩
  exact (input_size.add (PolyIn.comp (f := Instance.reduce) entries sz)).add (PolyIn.const 1)

/-- Retain the list of deletions. The time charges both searches per vertex. -/
theorem runs_extract {t : ShortOrder → ℕ} (ok : ReturnsOptimal solve) (run : M.Runs solve t) :
    ∃ p, PolyIn p Instance.n ∧ M.Runs (extract solve) (fun x => p x + t x.reduce) :=
  runs_decoded run pts_deletions (order_size_bound ok)

/-- Reading the length instead gives the source objective. -/
theorem runs_feedback_of_order {t : ShortOrder → ℕ} (ok : ReturnsOptimal solve)
    (run : M.Runs solve t) :
    ∃ p, PolyIn p Instance.n ∧ M.Runs feedback (fun x => p x + t x.reduce) := by
  obtain ⟨p,hp,machine⟩ :=
    runs_decoded run (PTS.length' pts_deletions) (order_size_bound ok)
  exact ⟨p,hp,M.of_eq machine (fun x => (extract_correct ok x).2.2.symm)⟩

end HasseJump.SixCycle
