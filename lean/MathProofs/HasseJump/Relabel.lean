import MathProofs.HasseJump.Treewidth

/-! # Relabeling the width and the unweighted objective -/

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

end HasseJump
