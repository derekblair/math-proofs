import MathProofs.HasseJump.ExpressionProbeElimTime
import MathProofs.HasseJump.ExpressionProbeNames

/-! # The two numerical rows per vertex -/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Finset
open Profiles (target)


def bit (p : Poset) (t : Tag) (j : ℕ) :=
  let g := coverRows p.code
  bif t.2 then entry g t.1 j || entry g j t.1 else decide (j = t.1)

def row (p : Poset) (t : Tag) := (List.range p.code.N).map (bit p t)

def check : Check := fun q =>
  Elim.contains (q.1.code.N,q.2.1.map (row q.1),row q.1 q.2.2)

theorem row_eq (p : Poset) (t : Fin p.code.N × Bool) :
    Elim.vector p.code.N (row p (name t)) = pairVector (target false p) t := by
  funext x
  have lt : x.val < (List.range p.code.N).length := by rw [List.length_range]; exact x.isLt
  rw [Elim.vector,row,getD_map _ _ lt,List.getElem_range]
  rcases t with ⟨i,d⟩
  cases d
  · simp only [bit,name,Bool.cond_false,decide_eq_true_eq,Fin.val_inj,pairVector]
  · have e : bit p (name (i,true)) x.val = true ↔ target false p i x := by
      simp only [bit,name,Bool.cond_true,Bool.or_eq_true,entry_coverRows,coversB_eq_true,
        target,Bool.cond_false,und]
    simp only [e,pairVector,Bool.cond_true]

theorem check_spec : Checks check := by
  intro p b B h t
  have eq : Elim.vector p.code.N '' {v | v ∈ b.map (row p)} =
      pairVector (target false p) '' (↑B : Set (Fin p.code.N × Bool)) := by
    ext v
    constructor
    · rintro ⟨r,m,rfl⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
      obtain ⟨a,ha,rfl⟩ := h.origin _ hu
      exact ⟨a,ha,(row_eq p a).symm⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨_,h.has a ha,rfl⟩,row_eq p a⟩
  change Elim.contains (p.code.N,b.map (row p),row p (name t)) = true ↔ _
  rw [Spanned,Elim.contains_iff,eq,row_eq]

variable {M : CostModel}

theorem pts_row {A : Type} [Code A] {P : A → Poset} {T : A → Tag}
    (p : PTS M P) (t : PTS M T) : PTS M fun i => row (P i) (T i) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have g : PTS M fun z : A × ℕ => coverRows (P z.1).code :=
    pts_up ((p.comp pts_posetCode).comp pts_coverRows)
  have x : PTS M fun z : A × ℕ => (T z.1).1 := pts_up t.fst'
  have y : PTS M fun z : A × ℕ => z.2 := PTS.snd
  exact PTS.map₂ (F := fun i => bit (P i) (T i)) (PTS.range' n)
    (PTS.cond' (pts_up t.snd') ((pts_entry g x y).or' (pts_entry g y x)) (PTS.eq' y x))

theorem pts_check : PTS M check := by
  have p : PTS M fun q : Poset × Bank × Tag => q.1 := PTS.fst
  have rows : PTS M fun q : Poset × Bank × Tag => q.2.1.map (row q.1) :=
    PTS.map₂ (F := fun q : Poset × Bank × Tag => row q.1) PTS.snd.fst'
      (pts_row (pts_up p) PTS.snd)
  exact (((p.comp pts_posetCode).comp pts_N).pair (rows.pair (pts_row p PTS.snd.snd'))).comp
    Elim.pts_contains

end HasseJump.Clique.Search.Probe.Table
