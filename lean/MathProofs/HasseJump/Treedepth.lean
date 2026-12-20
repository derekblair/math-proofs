import MathProofs.HasseJump.Counting
import MathProofs.HasseTreedepth.Height

/-!
# The lift of an elimination forest, and the height of the lift

An elimination forest `F` of a graph with adjacency `adj` gives one of depth `2d` for the lift
of every relation `R` inside the graph: the upper copy of a vertex keeps its place below the
upper copy of its parent, and the lower copy hangs below its own upper copy
(`ElimForest.lift`). So the Hasse diagram of the lift of the cover relation of an order of Hasse
treedepth at most `d` has treedepth at most `2d` (`treedepthLE_lift`). The lift has height at
most two for every relation (`heightLE_lift`).
-/

namespace HasseJump

open HasseTreedepth

section Forest

variable {V : Type*}

/-- The parent pointers of the lift of a forest: an upper copy is the parent of its lower copy,
and the upper copy of the parent of a vertex is the parent of the vertex's upper copy. -/
def liftParent (parent : V → Option V) : V × Bool → Option (V × Bool)
  | (v, true) => some (v, false)
  | (v, false) => (parent v).map (fun p => (p, true))

/-- The depths of the lift: an upper copy has twice the depth of its vertex, its lower copy one
less. -/
def liftDepth (depth : V → ℕ) : V × Bool → ℕ := fun v => 2 * depth v.1 - (if v.2 then 0 else 1)

theorem liftParent_true (parent : V → Option V) (v : V) :
    liftParent parent (v, true) = some (v, false) := rfl

theorem liftParent_false (parent : V → Option V) (v : V) :
    liftParent parent (v, false) = (parent v).map (fun p => (p, true)) := rfl

theorem liftDepth_true (depth : V → ℕ) (v : V) : liftDepth depth (v, true) = 2 * depth v := by
  simp [liftDepth]

theorem liftDepth_false (depth : V → ℕ) (v : V) :
    liftDepth depth (v, false) = 2 * depth v - 1 := by
  simp [liftDepth]

/-- The upper copies follow the ancestor chains of the forest. -/
theorem anc_lift_true : ∀ (parent : V → Option V) x y, Anc parent x y →
    Anc (liftParent parent) (x, true) (y, true) := by
  intro parent x y h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hstep hp hih =>
    rename_i b c
    exact Relation.ReflTransGen.trans hih
      (Relation.ReflTransGen.head (liftParent_true parent b)
        (Relation.ReflTransGen.single (by simp [liftParent_false, hp])))

/-- A nontrivial ancestor chain has a first step. -/
theorem anc_split {X : Type*} {r : X → X → Prop} {x y : X} (h : Relation.ReflTransGen r x y)
    (hne : x ≠ y) : ∃ z, r x z ∧ Relation.ReflTransGen r z y := by
  revert hne
  induction h with
  | refl => intro hne; exact absurd rfl hne
  | tail h' hr ih =>
    rename_i b c
    intro hne
    by_cases hab : x = b
    · subst hab
      exact ⟨c, hr, Relation.ReflTransGen.refl⟩
    · obtain ⟨z, hz, hrest⟩ := ih hab
      exact ⟨z, hz, Relation.ReflTransGen.tail hrest hr⟩

/-- **The lift of an elimination forest.** Its depth is twice the depth, and the two ends of
every step of the lift of `R` are ancestor and descendant, since `R` lies in the graph. -/
def liftForest (F : ElimForest V adj d) (R : V → V → Prop)
    (hR : ∀ x y, R x y → adj x y ∨ adj y x) (hirr : ∀ x, ¬ R x x) :
    ElimForest (V × Bool) (HasseAdj (LiftRel R)) (2 * d) where
  parent := liftParent F.parent
  depth := liftDepth F.depth
  depth_root := by
    rintro ⟨v, b⟩ h
    cases b with
    | false =>
      have hv : F.parent v = none := by
        rw [liftParent_false, Option.map_eq_none_iff] at h
        exact h
      rw [liftDepth_false, F.depth_root v hv]
    | true => exact absurd h (by simp [liftParent])
  depth_parent := by
    rintro ⟨v, b⟩ ⟨p, c⟩ h
    cases b with
    | false =>
      rw [liftParent_false] at h
      obtain ⟨p', hp', heq⟩ := Option.map_eq_some_iff.mp h
      have hpc : p' = p := congrArg Prod.fst heq
      have hcc : c = true := (congrArg Prod.snd heq).symm
      subst hcc
      rw [hpc] at hp'
      rw [liftDepth_false, liftDepth_true, F.depth_parent v p hp']
      have hpp := F.depth_pos p
      omega
    | true =>
      rw [liftParent_true] at h
      have hvc : v = p := congrArg Prod.fst (Option.some.inj h)
      have hcf : c = false := by simpa using congrArg Prod.snd (Option.some.inj h)
      subst hcf
      rw [hvc]
      rw [liftDepth_true, liftDepth_false]
      have hpp := F.depth_pos p
      omega
  depth_le := by
    rintro ⟨v, b⟩
    have h := F.depth_le v
    cases b with
    | true =>
      rw [liftDepth_true]
      omega
    | false =>
      rw [liftDepth_false]
      omega
  comparable := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    rw [HasseAdj, covers_lift, covers_lift] at h
    have step (v : V) : liftParent F.parent (v, true) = some (v, false) := liftParent_true _ v
    have up (x p : V) (hp : F.parent x = some p) : liftParent F.parent (x, false) = some (p, true) := by
      simp [liftParent_false, hp]
    have case1 : ∀ x y, Anc F.parent x y → x ≠ y →
        Anc (liftParent F.parent) (x, false) (y, true) := by
      intro x y hxy' hne
      obtain ⟨p, hp, hap⟩ := anc_split hxy' hne
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (up x p hp))
        (anc_lift_true F.parent p y hap)
    have case2 : ∀ x y, Anc F.parent y x →
        Anc (liftParent F.parent) (y, true) (x, false) := fun x y hyx' =>
      Relation.ReflTransGen.tail (anc_lift_true F.parent y x hyx') (step x)
    have key : ∀ x y, R x y → Anc (liftParent F.parent) (x, false) (y, true) ∨
        Anc (liftParent F.parent) (y, true) (x, false) := by
      intro x y hxy
      have hne : x ≠ y := fun e => hirr x (e ▸ hxy)
      rcases hR _ _ hxy with hadj | hadj
      · rcases F.comparable x y hadj with h' | h'
        · exact Or.inl (case1 x y h' hne)
        · exact Or.inr (case2 x y h')
      · rcases F.comparable y x hadj with h' | h'
        · exact Or.inr (case2 x y h')
        · exact Or.inl (case1 x y h' hne)
    rcases h with ⟨hi, hj, hrel⟩ | ⟨hi, hj, hrel⟩
    · have hi' : i = false := hi
      have hj' : j = true := hj
      have hrel' : a = b ∨ R a b := hrel
      rw [hi', hj']
      rcases hrel' with rfl | hxy
      · exact Or.inr (Relation.ReflTransGen.single (step _))
      · exact key a b hxy
    · have hj' : j = false := hi
      have hi' : i = true := hj
      have hrel' : b = a ∨ R b a := hrel
      rw [hi', hj']
      rcases hrel' with rfl | hyx
      · exact Or.inl (Relation.ReflTransGen.single (step _))
      · exact (key b a hyx).symm

/-- **The Hasse diagram of the lift has treedepth at most twice the treedepth.** -/
theorem treedepthLE_lift (R : V → V → Prop) (hR : ∀ x y, R x y → adj x y ∨ adj y x)
    (hirr : ∀ x, ¬ R x x) (h : TreedepthLE adj d) :
    TreedepthLE (HasseAdj (LiftRel R)) (2 * d) := by
  obtain ⟨F⟩ := h
  exact ⟨liftForest F R hR hirr⟩

/-- **The lift has height at most two**, for every relation. -/
theorem heightLE_lift (R : V → V → Prop) : HeightLE (LiftRel R) 2 := by
  refine heightLE_of_rank (fun v => if v.2 then 1 else 0) 1 ?_ ?_
  · rintro ⟨a, i⟩ ⟨b, j⟩ ⟨h₁, h₂, _⟩
    rw [h₁, h₂]
    simp
  · intro v
    split_ifs <;> omega

end Forest

end HasseJump
