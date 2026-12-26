import MathProofs.HasseJump.CliquePorts

/-! # Eliminating shortcuts across a cut of a directed expression

Refine a colour by the colours of the strict successors and predecessors
on this side of the cut. Comparisons use the full reachability order,
including paths that leave the cut and return. The refined colours
determine both comparisons and covers across the cut.
-/

namespace HasseJump.Clique.Dag
open HasseTreedepth Term Finset

abbrev Profile (K : Type) := K × Finset K × Finset K

variable {V K : Type} [DecidableEq V] [DecidableEq K]

def profile (lt : V → V → Prop) [DecidableRel lt] (t : Term V K) (x : V) : Profile K :=
  (t.color x, (t.verts.filter fun u => lt x u).image t.color,
    (t.verts.filter fun u => lt u x).image t.color)

variable {t : Term V K} {lt : V → V → Prop} [DecidableRel lt] {D : V → V → Prop}

theorem profile_eq {x y : V} :
    profile lt t x = profile lt t y ↔
      t.color x = t.color y ∧
      (t.verts.filter fun u => lt x u).image t.color =
        (t.verts.filter fun u => lt y u).image t.color ∧
      (t.verts.filter fun u => lt u x).image t.color =
        (t.verts.filter fun u => lt u y).image t.color := by
  simp only [profile, Prod.mk.injEq]

/-- Copy a path to an outside vertex. A path with an intermediate
vertex must still have one after copying. -/
private theorem copy_path (reach : ∀ a b, lt a b ↔ Relation.TransGen D a b)
    (tr : ∀ a b c, lt a b → lt b c → lt a c) (tw : t.Twins D) {x y z : V}
    (hx : x ∈ t.verts) (hy : y ∈ t.verts) (base : t.color x = t.color y)
    (same : (t.verts.filter fun u => lt x u).image t.color =
      (t.verts.filter fun u => lt y u).image t.color)
    (hz : z ∉ t.verts) :
    (lt x z → lt y z) ∧ ((∃ u, lt x u ∧ lt u z) → ∃ v, lt y v ∧ lt v z) := by
  -- If the penultimate vertex is inside, move it to a strict successor
  -- of y with its colour. Otherwise keep it and use the shorter path.
  have step {u w : V} (xu : lt x u) (uw : D u w) (hw : w ∉ t.verts)
      (prev : u ∉ t.verts → lt y u) : ∃ v, lt y v ∧ lt v w := by
    by_cases hu : u ∈ t.verts
    · have hit : t.color u ∈ (t.verts.filter fun a => lt y a).image t.color := by
        rw [← same]
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,xu⟩,rfl⟩
      obtain ⟨v,hv,vu⟩ := mem_image.mp hit
      obtain ⟨hv,yv⟩ := mem_filter.mp hv
      have vw := (tw u hu v hv vu.symm w hw).1.mp uw
      exact ⟨v,yv,(reach v w).mpr (.single vw)⟩
    · exact ⟨u,prev hu,(reach u w).mpr (.single uw)⟩
  have move {w : V} (p : Relation.TransGen D x w) : w ∉ t.verts → lt y w := by
    induction p with
    | single xw =>
      intro hw
      exact (reach _ _).mpr (.single ((tw x hx y hy base _ hw).1.mp xw))
    | tail p uw ih =>
      intro hw
      obtain ⟨v,yv,vw⟩ := step ((reach _ _).mpr p) uw hw ih
      exact tr _ _ _ yv vw
  refine ⟨fun xz => move ((reach _ _).mp xz) hz, ?_⟩
  rintro ⟨u,xu,uz⟩
  have last {a : V} (xa : lt x a) (az : D a z) : ∃ v, lt y v ∧ lt v z :=
    step xa az hz (move ((reach _ _).mp xa))
  cases (reach u z).mp uz with
  | single e => exact last xu e
  | tail p e => exact last (tr _ _ _ xu ((reach _ _).mpr p)) e

private theorem outward (reach : ∀ a b, lt a b ↔ Relation.TransGen D a b)
    (tr : ∀ a b c, lt a b → lt b c → lt a c) (tw : t.Twins D) {x y z : V}
    (hx : x ∈ t.verts) (hy : y ∈ t.verts) (base : t.color x = t.color y)
    (same : (t.verts.filter fun u => lt x u).image t.color =
      (t.verts.filter fun u => lt y u).image t.color)
    (hz : z ∉ t.verts) :
    (lt x z ↔ lt y z) ∧ (Covers lt x z ↔ Covers lt y z) := by
  have f := copy_path reach tr tw hx hy base same hz
  have b := copy_path reach tr tw hy hx base.symm same.symm hz
  refine ⟨⟨f.1,b.1⟩,?_,?_⟩
  · intro h
    refine ⟨f.1 h.1,?_⟩
    intro u yu uz
    obtain ⟨v,xv,vz⟩ := b.2 ⟨u,yu,uz⟩
    exact h.2 v xv vz
  · intro h
    refine ⟨b.1 h.1,?_⟩
    intro u xu uz
    obtain ⟨v,yv,vz⟩ := f.2 ⟨u,xu,uz⟩
    exact h.2 v yv vz

omit [DecidableEq V] in
private theorem reverse_path {x y : V} (p : Relation.TransGen D x y) :
    Relation.TransGen (fun a b => D b a) y x := by
  induction p using Relation.TransGen.trans_induction_on with
  | single e => exact .single e
  | trans _ _ ih₁ ih₂ => exact Relation.TransGen.trans ih₂ ih₁

omit [DecidableEq V] [DecidableRel lt] in
private theorem reverse_cover {x z : V} :
    Covers lt z x ↔ Covers (fun a b => lt b a) x z :=
  ⟨fun h => ⟨h.1,fun u ux zu => h.2 u zu ux⟩,fun h => ⟨h.1,fun u zu ux => h.2 u ux zu⟩⟩

theorem outside [IsStrictOrder V lt]
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) (tw : t.Twins D) {x y z : V}
    (hx : x ∈ t.verts) (hy : y ∈ t.verts) (e : profile lt t x = profile lt t y)
    (hz : z ∉ t.verts) :
    ((lt x z ↔ lt y z) ∧ (lt z x ↔ lt z y)) ∧
      ((Covers lt x z ↔ Covers lt y z) ∧ (Covers lt z x ↔ Covers lt z y)) := by
  obtain ⟨base,up,down⟩ := profile_eq.mp e
  have f := outward reach (fun _ _ _ ab bc => trans_of lt ab bc) tw hx hy base up hz
  have back : ∀ a b, lt b a ↔ Relation.TransGen (fun u v => D v u) a b := by
    intro a b
    exact ⟨fun h => reverse_path ((reach b a).mp h),
      fun p => (reach b a).mpr (reverse_path (D := fun u v => D v u) p)⟩
  have rev : t.Twins (fun u v => D v u) :=
    fun a ha b hb ab w hw => ⟨(tw a ha b hb ab w hw).2,(tw a ha b hb ab w hw).1⟩
  letI : DecidableRel (fun a b => lt b a) := fun a b => inferInstanceAs (Decidable (lt b a))
  have b := outward (lt := fun a b => lt b a) (D := fun u v => D v u) back
    (fun _ _ _ ab bc => trans_of lt bc ab) rev hx hy base down hz
  refine ⟨⟨f.1,b.1⟩,f.2,?_⟩
  rw [reverse_cover (lt := lt) (x := x),reverse_cover (lt := lt) (x := y)]
  exact b.2

end HasseJump.Clique.Dag
