import MathProofs.HasseJump.SixCycleCode

/-! # Transport of the six-cycle objective and width to coded orders -/

namespace HasseJump
open Finset HasseTreedepth Param

/-- Pull the forest of bags back along a vertex renaming. -/
theorem treewidthLE_comap {X Y : Type} {G : X → X → Prop} {H : Y → Y → Prop}
    (e : Y ≃ X) (adj : ∀ u v, H u v → G (e u) (e v)) {t : ℕ}
    (h : TreewidthLE G t) : TreewidthLE H t := by
  obtain ⟨T⟩ := h
  let B := fun i => (T.bag i).map e.symm.toEmbedding
  have mem (i) (y : Y) : y ∈ B i ↔ e y ∈ T.bag i := by
    unfold B
    rw [mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      simpa using hv
    · exact fun hy => ⟨e y,hy,e.symm_apply_apply y⟩
  refine ⟨⟨T.Node,T.finite,T.height,T.forest,B,?_,fun y => T.home (e y),
    fun y => (mem _ _).mpr (T.occurs _),
    fun i y hy => T.above _ _ ((mem _ _).mp hy),
    fun i j y hy h₁ h₂ => (mem _ _).mpr (T.connected _ _ _ ((mem _ _).mp hy) h₁ h₂),?_⟩⟩
  · intro i
    simpa only [B,card_map] using T.small i
  · intro u v huv
    obtain ⟨i,hu,hv⟩ := T.edge _ _ (adj u v huv)
    exact ⟨i,(mem i u).mpr hu,(mem i v).mpr hv⟩

/-- Transport the objective itself, including the case of the empty order. -/
theorem maxBumps_equiv {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {R : X → X → Prop} {S : Y → Y → Prop} [DecidableRel R] [DecidableRel S]
    (e : X ≃ Y) (h : ∀ u v, R u v ↔ S (e u) (e v)) :
    maxBumps (R := S) univ = maxBumps (R := R) univ := by
  have hu : (univ : Finset X).map e.toEmbedding = univ :=
    eq_univ_of_forall fun y => mem_map.mpr ⟨e.symm y,mem_univ _,e.apply_symm_apply y⟩
  unfold maxBumps
  rw [← hu,exts_map (ltX := R) (ltY := S) e.toEmbedding univ (fun u _ v _ => h u v),
    Finset.sup_image]
  exact Finset.sup_congr rfl fun _ _ => bumps_map e.toEmbedding (fun u _ v _ => h u v)

abbrev ShortOrder := {Q : Poset // Q.code.height ≤ 2}

/-- The unweighted problem asks for the value alone. -/
noncomputable def jumpNumber (p : Poset) :=
  p.code.N - 1 - maxBumps (R := p.code.rel) univ

namespace SixCycle
open URMTreewidth

/-- Undo the offset using truncated subtraction, including when n = m = 0. -/
def decode (r : Raw) (j : ℕ) := j - (r.1 + 2 * r.2.length - 1)

namespace Instance
variable (x : Instance)

theorem target_order : x.target.IsPoset :=
  PosetCode.isPoset_of_equiv (P := x.target) x.numbering.symm x.rel_target

theorem target_height : x.target.height ≤ 2 :=
  PosetCode.height_le_of_equiv (P := x.target) x.numbering.symm x.rel_target (height x.graph)

def reduce : ShortOrder := ⟨⟨x.target,x.target_order⟩,x.target_height⟩

theorem target_size : x.reduce.val.code.N = 2 * x.n + 4 * x.edges.length := by
  change 2 * (x.n + 2 * x.edges.length) = _
  omega

noncomputable def sourceWidth := treewidth x.graph.underlying.Adj

theorem target_width :
    treewidth (HasseAdj x.reduce.val.code.rel) ≤ max (2 * x.sourceWidth + 1) 7 := by
  apply Nat.sInf_le (s := {t | TreewidthLE (HasseAdj x.target.rel) t})
  refine treewidthLE_comap (H := HasseAdj x.target.rel) x.numbering.symm ?_ (width x.graph (treewidth_attained _))
  intro a b h
  exact h.imp (covers_comap x.numbering.symm x.rel_target).mp
    (covers_comap x.numbering.symm x.rel_target).mp

theorem target_bumps :
    maxBumps (R := x.target.rel) univ = maxInducedDAG x.graph + 2 * x.edges.length := by
  have eq := maxBumps_equiv (R := x.target.rel) (S := rel x.graph) x.numbering.symm x.rel_target
  rw [← eq,max_bumps,x.arc_count]

theorem target_jump :
    jumpNumber x.reduce.val = x.n + 2 * x.edges.length + dfvs x.graph - 1 := by
  have le : maxInducedDAG x.graph ≤ x.n := by
    obtain ⟨U,_,eq⟩ := exists_inducedDAG_eq_maxInducedDAG x.graph
    rw [← eq]
    simpa only [Fintype.card_fin] using card_le_univ U
  unfold jumpNumber
  rw [target_size]
  change _ - maxBumps (R := x.target.rel) univ = _
  rw [target_bumps,dfvs,Fintype.card_fin]
  omega

theorem decode_jump : decode x.raw (jumpNumber x.reduce.val) = dfvs x.graph := by
  rw [target_jump]
  simp only [decode,raw,List.length_map,dfvs,Fintype.card_fin]
  omega

end Instance
end SixCycle
end HasseJump
