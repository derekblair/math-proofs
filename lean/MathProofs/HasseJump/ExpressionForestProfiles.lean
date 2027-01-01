import MathProofs.HasseJump.ExpressionForestCost
import MathProofs.HasseJump.ExpressionProfileCost

/-! # Three colours when the profile quotient is a forest

The quotient uses one representative of each pair of strict order
rows. Restoring duplicates costs two instructions per vertex.
-/

namespace HasseJump.Clique.Search.Woods
open HasseTreedepth Param Finset
open Profiles (quotient project embed)
open Slots.Syntax (Source source named encode_length)

variable (p : Poset)

def raw : Source := (3,p.code.N,(build p (order p)).2)

theorem raw_spec (h : passes p = true) :
    ∃ t : Tree (Fin p.code.N), t.Presents true (Covers p.code.rel) ∧
      raw p = source t ∧ t.nodes ≤ 5*p.code.N + 1 := by
  obtain ⟨xs,eq,nd,all,thin⟩ := listed p h
  obtain ⟨t,a⟩ := rebuild (p := p) nd thin
  have len : xs.length = p.code.N := by
    rw [passes,decide_eq_true_eq,← eq,List.length_map] at h
    exact h
  refine ⟨t,⟨a.valid,fun x => (a.mem x).mpr (all x),
    fun x y => a.arcs x (all x) y (all y)⟩,?_,?_⟩
  · rw [raw,← eq,a.code] <;> rfl
  · have sz := a.size
    rw [len] at sz
    exact sz

def eligible := passes (quotient p)

def forestTape := Profiles.inflate p (raw (quotient p))

theorem forest_eligible (h : ForestAfter (HasseAdj p.code.rel) ∅) : eligible p = true := by
  apply (passes_iff (quotient p)).mpr
  intro s hs _
  obtain ⟨z,hz,one⟩ := h (s.image (embed p)) (hs.image _) (by simp)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have lift (y) (a : HasseAdj (quotient p).code.rel x y) :
      HasseAdj p.code.rel (embed p x) (embed p y) := by
    apply (Profiles.target_eq false p (embed p x) (embed p y)).mp
    erw [Profiles.project_embed p x,Profiles.project_embed p y]
    exact a
  refine ⟨x,hx,fun y hy w hw a c => ?_⟩
  have eq := one _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hw) (lift y a) (lift w c)
  exact (Profiles.project_embed p y).symm.trans
    ((congrArg (project p) eq).trans (Profiles.project_embed p w))

theorem forest_spec (h : eligible p = true) :
    ∃ t : Tree (Fin p.code.N), t.Presents true (Covers p.code.rel) ∧
      t.Presents false (und (Covers p.code.rel)) ∧ forestTape p = source t ∧
      (named t).length ≤ 5*p.code.N + 1 := by
  obtain ⟨u,hu,e,small⟩ := raw_spec (quotient p) h
  obtain ⟨pull,len⟩ := Profiles.clone_spec (project p) true (Profiles.onto p) hu.1
  have a := pull.presents hu (Profiles.covers_iff p)
  rw [Profiles.full_card hu.2.1,Profiles.full_card a.2.1] at len
  refine ⟨_,a,⟨a.1,a.2.1,fun x y => ?_⟩,?_,?_⟩
  · exact (symmetric_read (Profiles.clone (project p) u) x y).trans (or_congr (a.2.2 x y) (a.2.2 y x))
  · rw [forestTape,e,Profiles.inflate_eq]
  · rw [named,encode_length]
    have := Profiles.size_le p
    omega

theorem three (d : Bool) (h : eligible p = true) : Profiles.width d p ≤ 3 := by
  obtain ⟨t,a,b,_⟩ := forest_spec p h
  apply ((Profiles.original_spec d p).2.1 _).mp
  cases d
  · exact ⟨t,b⟩
  · exact ⟨t,a⟩

variable {M : CostModel}

theorem pts_raw : PTS M raw :=
  (PTS.const 3).pair ((pts_posetCode.comp pts_N).pair pts_build.snd')

theorem pts_eligible : PTS M eligible := Profiles.pts_quotient.comp pts_passes

theorem pts_forestTape : PTS M forestTape :=
  (PTS.ident.pair (Profiles.pts_quotient.comp pts_raw)).comp Profiles.pts_inflate

end HasseJump.Clique.Search.Woods
