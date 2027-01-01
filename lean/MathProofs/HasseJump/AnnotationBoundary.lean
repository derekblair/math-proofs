import MathProofs.HasseJump.AnnotationNames

/-! # Reconstructing flags on either side of a cut

A child flag is consumed exactly when a selected pair crosses to the
other child in its direction. We need the implication in both directions
to recover the original questions from a successful run.
-/

namespace HasseJump.Clique.Verifier
open Term Finset

variable {V K X Y : Type}

/-- The internal selection, read through the name map. -/
def Inside (S : V → V → Bool) (f : X → V) (g : Graph X (Ports K)) : Prop :=
  ∀ x y, g.edge true x y ↔ S (f x) (f y) = true

variable [DecidableEq V] [Fintype V]

def Boundary (S : V → V → Bool) (t : Term V K) (f : X → V) (g : Graph X (Ports K)) : Prop :=
  ∀ b x, slot b (g.color x) = true ↔ f x ∈ ports t S b

variable {S C : V → V → Bool} {t u v : Term V K}

theorem ports_split (ok : Feasible C S) (union : t.verts = u.verts ∪ v.verts)
    {x : V} (hx : x ∈ u.verts) (b : Bool) :
    x ∈ ports t S b ↔ x ∈ ports u S b ∧
      ¬ ∃ y ∈ v.verts, (if b then S x y else S y x) = true := by
  constructor
  · intro openSlot
    obtain ⟨_,y,hy,e⟩ := mem_filter.mp openSlot
    rw [union,mem_union] at hy
    refine ⟨mem_filter.mpr ⟨hx,y,fun hu => hy (.inl hu),e⟩,?_⟩
    rintro ⟨z,hz,ez⟩
    have eq : y = z := by
      cases b with
      | false => exact ok.2.2.1 x y z e ez
      | true => exact ok.2.1 x y z e ez
    exact hy (.inr (eq.symm ▸ hz))
  · rintro ⟨openSlot,no⟩
    obtain ⟨_,y,hy,e⟩ := mem_filter.mp openSlot
    refine mem_filter.mpr ⟨?_,y,?_,e⟩
    · rw [union]
      exact mem_union_left _ hx
    · rw [union,mem_union]
      exact fun h => h.elim hy (fun h' => no ⟨y,h',e⟩)

/-- On the crossing branch both old flags are forced, one by the
pairing rule and the other by the definition of an exposed port. -/
theorem boundary_step (ok : Feasible C S) (union : t.verts = u.verts ∪ v.verts)
    (sep : ∀ y ∈ v.verts, y ∉ u.verts) {x : V} (hx : x ∈ u.verts) (b : Bool)
    (old new : Prop) (cross : Y → Prop) (h : Y → V)
    (mem : ∀ y, h y ∈ v.verts) (onto : ∀ z ∈ v.verts, ∃ y, h y = z)
    (read : ∀ y, cross y ↔ (if b then S x (h y) else S (h y) x) = true)
    (uses : ∀ y, cross y → old) (clear : new ↔ old ∧ ¬ ∃ y, cross y) :
    (new ↔ x ∈ ports t S b) ↔ (old ↔ x ∈ ports u S b) := by
  have eq : (∃ y, cross y) ↔ ∃ z ∈ v.verts, (if b then S x z else S z x) = true := by
    constructor
    · rintro ⟨y,e⟩
      exact ⟨h y,mem y,(read y).mp e⟩
    · rintro ⟨z,hz,e⟩
      obtain ⟨y,rfl⟩ := onto z hz
      exact ⟨y,(read y).mpr e⟩
  rw [clear,ports_split ok union hx b,← eq]
  by_cases c : ∃ y, cross y
  · obtain ⟨y,e⟩ := c
    have exposed : x ∈ ports u S b :=
      mem_filter.mpr ⟨hx,h y,sep _ (mem y),(read y).mp e⟩
    have both := iff_of_true (uses y e) exposed
    exact iff_of_true (and_congr both Iff.rfl) both
  · simp [c]

variable [DecidableEq K] {f : X → V} {g : Graph X (Ports K)}

theorem Boundary.room {D : V → V → Prop} {lt : V → V → Prop} [DecidableRel lt]
    [IsStrictOrder V lt] (flags : Boundary S t f g) (names : Named t f g)
    (ctx : t.Context true D) (lo : ∀ x y, HasseTreedepth.Covers lt x y → D x y)
    (hi : ∀ x y, D x y → lt x y) (ok : Feasible (coversB lt) S) :
    Script.Room g := by
  intro b x y same hx hy
  apply names.inj
  exact port_unique ctx.outside lo hi ok b ((flags b x).mp hx) ((flags b y).mp hy)
    ((names.label x).symm.trans (same.trans (names.label y)))

omit [DecidableEq V] [Fintype V] [DecidableEq K] in
theorem unary_inside (f : X → V) (g : Graph X (Ports K)) (a : K → K)
    (r : K → K → Prop) (S : V → V → Bool) :
    Inside S f (g.rewrite (Script.rename a) (Script.add r)) ↔ Inside S f g := by
  simp [Inside,Graph.rewrite,Script.add]

end HasseJump.Clique.Verifier
