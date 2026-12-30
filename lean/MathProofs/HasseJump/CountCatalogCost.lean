import MathProofs.HasseJump.CountWindowFlags
import MathProofs.HasseJump.CountPreparationTime

/-! # Time and encoded size of full-window row generation

Compute the bank of state universes on the same padded input as the
numerical traversal. The signed score list is generated once, outside
that traversal. The output consists of sheets, not arithmetic lines.
-/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param
open Frontier.Transfer.Traversal
open Targets (Source)
open Scores (Pair)

variable {M : CostModel}

theorem pts_keys : PTS M fun q : List State × List Pair => keys q.1 q.2 := by
  have test : PTS M fun q : Key × Key => same q.1 q.2 :=
    (pts_stateEq PTS.fst.fst' PTS.snd.fst').and'
      ((PTS.fst.snd'.pair PTS.snd.snd').comp Scores.pts_equal)
  exact (PTS.product' PTS.fst PTS.snd).comp (Distinct.pts_keep same test)

abbrev Raw := (Bank × Targets.Catalog) × List Pair

theorem pts_expand : PTS M fun q : Raw => expand q.1.1 q.2 q.1.2 := by
  have b : PTS M fun q : Raw × Targets.Sheet => q.2.2.2.1 := PTS.snd.snd'.snd'.fst'
  have states := PTS.getD' PTS.fst.fst'.fst' (PTS.length' b) []
  have f : PTS M fun q : Raw × Targets.Sheet => fill q.1.1.1 q.1.2 q.2 :=
    PTS.snd.fst'.pair (PTS.snd.snd'.fst'.pair (b.pair
      ((states.pair PTS.fst.snd').comp pts_keys)))
  exact PTS.fst.snd'.fst'.pair (PTS.map₂ (F := fun q : Raw => fill q.1.1 q.2)
    PTS.fst.snd'.snd'.snd' f)

private def pass (x : Input) := (bank (depth x.val.1.code.N x.val.2.1),Targets.accepted x)

private theorem pts_pass : PTS M fun y : WithSpace => pass y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have n := x.fst'.comp (pts_posetCode.comp pts_N)
  have k := ((PTS.const 5).mul (x.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)
  let depthOf := fun y : WithSpace => depth y.val.1.val.1.code.N y.val.1.val.2.1
  have d : PTS M depthOf := by
    refine ((PTS.cond' (PTS.le' k n) k n).add (PTS.const 1)).of_eq fun y => ?_
    by_cases h : 5*(y.val.1.val.2.1+1)+1 ≤ y.val.1.val.1.code.N <;>
      simp [depthOf,depth,min_def,h] <;> omega
  have pad (y : WithSpace) : Q (depthOf y) ≤ y.val.2 :=
    (Q_mono (show depthOf y ≤ universeIndex y.val.1.val.2.1 from
      Nat.succ_le_succ (min_le_left _ _))).trans
      (show Q (universeIndex y.val.1.val.2.1) ≤ y.val.2 from y.property)
  have st : PTS M fun y : WithSpace => (⟨(depthOf y,y.val.2),pad y⟩ : StIn) :=
    (d.pair v.snd').recode fun _ => rfl
  exact (st.comp pts_univP).pair Targets.pts_accepted

private theorem pass_time (M : CostModel) :
    ∃ t, M.Runs pass t ∧ PolyIn t (fun x => Q (universeIndex x.val.2.1) + csize x) := by
  have v : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  have d : PTS M fun x : Input => universeIndex x.val.2.1 :=
    (((PTS.const 5).mul (v.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1)
  exact Frontier.unpadPower (f := pass) (d.add (PTS.const 4))
    (((PTS.const 2).mul d).add (PTS.const 4)) pts_pass

noncomputable def scale (s : Source) :=
  Q (universeIndex (treewidth (HasseAdj s.1.code.rel))) + Scores.measure s

/-- Preserve the ordered scores for a readout of the entire window. -/
def raw (s : Source) : Raw :=
  (pass (selectInput s.1 (Targets.clipped s.1.code.N s.2)),Scores.ordered s)

theorem raw_cost (M : CostModel) :
    (∃ t, M.Runs raw t ∧ PolyIn t scale) ∧ PolyIn (fun s => csize (raw s)) scale := by
  have p : PTS M fun s : Source => s.1 := PTS.fst
  have w : PTS M fun s : Source => s.2 := PTS.snd
  have weights := ((p.comp (pts_posetCode.comp pts_N)).pair w).comp Targets.pts_clipped
  obtain ⟨_,traverse,t⟩ := accepted_poly (pass_time M) p weights Scores.input_poly
  have side := PolyIn.comp (f := fun s : Source => Targets.padded s.1 s.2)
    (pts_pass (M := M)).2 (Targets.padded_size p w Scores.input_poly)
  obtain ⟨⟨_,sort,work⟩,size⟩ := Scores.ordered_cost M
  have self : PolyIn scale scale := PolyIn.self
  have d : PolyIn Scores.measure scale := self.mono fun _ => Nat.le_add_left _ _
  have order := PolyIn.comp (f := fun s : Source => s) work d
  have words := PolyIn.comp (f := fun s : Source => s) size d
  have room : PolyIn (fun s => csize (raw s)) scale := (side.add words).add (PolyIn.const 1)
  exact ⟨⟨_,M.pair traverse sort,t.add order⟩,room⟩

def fromRaw (q : Raw) := expand q.1.1 q.2 q.1.2

theorem fromRaw_eq (s : Source) : fromRaw (raw s) = generate s := rfl

theorem generate_cost (M : CostModel) :
    (∃ t, M.Runs generate t ∧ PolyIn t scale) ∧
      PolyIn (fun s => csize (generate s)) scale := by
  obtain ⟨⟨_,gen,work⟩,room⟩ := raw_cost M
  obtain ⟨⟨_,build,time⟩,out⟩ := pts_expand (M := M)
  have execute := M.comp gen build
  exact ⟨⟨_,execute,work.add
    (PolyIn.comp (f := raw) time room)⟩,PolyIn.comp (f := raw) out room⟩

end HasseJump.CountProgram.Window.Catalog
