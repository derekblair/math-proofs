import MathProofs.SchreierDipole.Cosets

/-! Passage to a permutation image and to quotients by normal subgroups.
The quotient graph is unchanged exactly in the step where the kernel is
already contained in the stabilizer. -/
namespace SchreierDipole

theorem Walk.map {V W : Type*} {E : V → V → Prop} {D : W → W → Prop}
    (f : V → W) (adj : ∀ u v, E u v → D (f u) (f v)) {x y l} (h : Walk E x l y) :
    Walk D (f x) (l.map f) (f y) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (adj _ _ e) ih

theorem Dyadic.map {V W : Type*} {E : V → V → Prop} {D : W → W → Prop}
    (f : V → W) (inj : Function.Injective f) (adj : ∀ u v, E u v → D (f u) (f v))
    (h : Dyadic E) : Dyadic D := by
  obtain ⟨k, hk, x, l, hw, nd, hl⟩ := h
  exact ⟨k, hk, _, _, hw.map f adj, nd.map inj, by simpa using hl⟩

variable {G K : Type*} [Group G] [Group K] (H : Subgroup G) (f : G →* K)

def project : Coset H → Coset (H.map f) :=
  Quotient.map f fun a b hab => by
    apply QuotientGroup.rightRel_apply.mpr
    exact ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab, by simp⟩

theorem project_move (a : Coset H) (g : G) :
    project H f (move H g a) = move (H.map f) (f g) (project H f a) := by
  refine Quotient.inductionOn a ?_
  intro x
  exact congrArg (coset (H.map f)) (map_mul f x g)

theorem bijective (onto : Function.Surjective f) (ker : f.ker ≤ H) :
    Function.Bijective (project H f) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y he
    obtain ⟨z, hz, eq⟩ := (coset_eq (H.map f) (f x) (f y)).mp he
    have h : z⁻¹ * (y * x⁻¹) ∈ f.ker := by simp [MonoidHom.mem_ker, eq]
    apply (coset_eq H x y).mpr
    simpa using H.mul_mem hz (ker h)
  · intro b
    refine Quotient.inductionOn b ?_
    intro y
    obtain ⟨x, rfl⟩ := onto y
    exact ⟨coset H x, rfl⟩

variable {x y : G}

theorem proper_image (onto : Function.Surjective f) (ker : f.ker ≤ H)
    (h : Proper H x y) : Proper (H.map f) (f x) (f y) := by
  obtain ⟨inj,surj⟩ := bijective H f onto ker
  intro b
  obtain ⟨a,rfl⟩ := surj b
  rw [← project_move, ← project_move]
  exact ⟨fun e => (h a).1 (inj e), fun e => (h a).2.1 (inj e), fun e => (h a).2.2 (inj e)⟩

theorem pullback (onto : Function.Surjective f) (ker : f.ker ≤ H)
    (h : Dyadic (Edge (H.map f) (f x) (f y))) : Dyadic (Edge H x y) := by
  let e := Equiv.ofBijective _ (bijective H f onto ker)
  have compat (a : Coset (H.map f)) (g : G) :
      e.symm (move (H.map f) (f g) a) = move H g (e.symm a) := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change _ = project H f (move H g _)
    rw [project_move]
    exact congrArg (move _ _) (e.apply_symm_apply a).symm
  let k : Vertex (Coset (H.map f)) → Vertex (Coset H) := Prod.map id e.symm
  have inj : Function.Injective k := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (e.symm.injective h₂)
  have step (a b : Coset (H.map f)) :
      Edge (H.map f) (f x) (f y) (false,a) (true,b) →
      Edge H x y (false,e.symm a) (true,e.symm b) := by
    rintro (h | h | h)
    · exact Or.inl (congrArg e.symm h)
    · exact Or.inr (Or.inl ((compat _ x).symm.trans (congrArg e.symm h)))
    · exact Or.inr (Or.inr ((compat _ y).symm.trans (congrArg e.symm h)))
  apply h.map k inj
  rintro ⟨_ | _,a⟩ ⟨_ | _,b⟩
  · exact id
  · exact step _ _
  · exact step _ _
  · exact id

theorem meta_image [IsMulCommutative (commutator G)] (onto : Function.Surjective f) :
    IsMulCommutative (commutator K) := by
  rw [← map_commutator_of_surjective onto]
  infer_instance

theorem generated_image (onto : Function.Surjective f)
    (gen : Subgroup.closure ({x, y} : Set G) = ⊤) :
    Subgroup.closure ({f x, f y} : Set K) = ⊤ := by
  have h := congrArg (Subgroup.map f) gen
  simpa only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton, Subgroup.map_top,
    f.range_eq_top_of_surjective onto] using h

end SchreierDipole
