import MathProofs.HasseJump.ExpressionProbeService
import MathProofs.HasseJump.ExpressionProbeValueTime

/-! # Only the optimum value involves constrained minimization

A single extra exclusion determines membership in the least minimum
side. The remaining service takes one ordinary cut and supplies tests
for its two sides. It receives no terminal sets.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : V → V → Prop} [DecidableRel G]
  {T W : Finset V}

theorem forced (sub : W ⊆ T) (x : V) :
    x ∈ solve G T W ↔ x ∈ W ∨
      cutRank G (solve G T W) < cutRank G (solve G (insert x T) W) := by
  have old := solve_spec (G := G) sub
  have new := solve_spec (G := G) (sub.trans (subset_insert x T))
  have wa : W ⊆ solve G T W := by
    intro y m
    have hit : y ∈ T ∩ solve G T W := by rw [old.1]; exact m
    exact (mem_inter.mp hit).2
  by_cases fixed : x ∈ W
  · exact iff_of_true (wa fixed) (.inl fixed)
  have away : x ∉ solve G (insert x T) W := by
    intro m
    apply fixed
    rw [← new.1]
    exact mem_inter.mpr ⟨mem_insert_self x T,m⟩
  have alt := new.1
  rw [insert_inter_of_notMem away] at alt
  constructor
  · intro hit
    refine .inr (lt_of_not_ge fun le => ?_)
    have cert : RankCertificate G T W (solve G (insert x T) W) :=
      certificate_of_minimum alt fun A e => le.trans (old.minimum A e)
    exact away ((solve_least sub).2 _ cert hit)
  · rintro (m | lt)
    · exact wa m
    by_contra miss
    exact lt.not_ge (new.minimum _ (by rw [insert_inter_of_notMem miss,old.1]))

namespace Numeric
open HasseTreedepth Param Exterior
open Cuts.Numeric (code inside)
open Profiles (target)

def Values (f : Value) :=
  ∀ (p : Poset) (T W : Finset (Fin p.code.N)), W ⊆ T →
    f (p,code T,code W) = cutRank (target false p) (solve (target false p) T W)

abbrev Bases := Poset × List ℕ → List ℕ × List ℕ

def Extracts (b : Bases) :=
  ∀ (p : Poset) (A : Finset (Fin p.code.N)), ∃ U L,
    Sound (target false p) ⟨A,U,L⟩ ∧ max U.card L.card ≤ cutRank (target false p) A ∧
      b (p,code A) = (code U,code L)

def assemble (f : Value) (b : Bases) : Service :=
  fun q => (reconstruct f q,b (q.1,reconstruct f q))

variable {f : Value} {b : Bases} {M : CostModel}

theorem reconstruct_eq (h : Values f) (p : Poset) (T W : Finset (Fin p.code.N))
    (sub : W ⊆ T) : reconstruct f (p,code T,code W) = code (solve (target false p) T W) := by
  rw [reconstruct,← List.map_coe_finRange_eq_range,List.filter_map,code (solve _ _ _),
    Frontier.Exact.row,Frontier.listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_def,decide_eq_true_eq,inside,← singleton_code x,merge_eq,
    singleton_union,h p T W sub,h p (insert x T) W (sub.trans (subset_insert x T))]
  exact (forced sub x).symm

theorem assemble_returns (h : Values f) (ok : Extracts b) : Returns (assemble f b) := by
  intro p T W sub
  obtain ⟨U,L,sound,size,eq⟩ := ok p (solve (target false p) T W)
  refine ⟨⟨solve (target false p) T W,U,L⟩,⟨solve_spec sub,sound,size⟩,?_⟩
  simp only [assemble,reconstruct_eq h p T W sub,eq,encode]

theorem via_values (h : Values f) (ok : Extracts b) (time : PTS M f) (cost : PTS M b) :
    (∀ d, Tapes M d (fun _ => True) (budget d)) ∧ Reports M (fun _ => True) := by
  have side := pts_reconstruct time
  exact reduction (assemble_returns h ok) (side.pair ((PTS.fst.pair side).comp cost))

end Numeric
end HasseJump.Clique.Search.Probe
