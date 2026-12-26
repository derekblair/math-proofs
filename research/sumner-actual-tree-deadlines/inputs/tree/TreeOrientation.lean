import TreeAttachment
import MedianIndexedGlue

namespace SumnerTree
open SimpleGraph SumnerMedian
variable {V : Type*} {G : SimpleGraph V}

abbrev BranchIndex (core : Set V) := (G.induce coreᶜ).ConnectedComponent

noncomputable def crossing (core : Set V) (tree : G.IsTree)
    (con : (G.induce core).Connected) (i : BranchIndex (G := G) core) : core × ↑i.supp :=
  Classical.choose (indexedAttachment core tree con i)

theorem crossing_edge (core : Set V) (tree : G.IsTree)
    (con : (G.induce core).Connected) (i : BranchIndex (G := G) core) :
    G.Adj (crossing core tree con i).1.val (crossing core tree con i).2.val.val :=
  (Classical.choose_spec (indexedAttachment core tree con i)).1

theorem crossing_unique (core : Set V) (tree : G.IsTree)
    (con : (G.induce core).Connected) (i : BranchIndex (G := G) core)
    (u : core) (v : i.supp) (h : G.Adj u.val v.val.val) :
    (u,v) = crossing core tree con i :=
  (Classical.choose_spec (indexedAttachment core tree con i)).2 _ h

noncomputable def crossingDir (core : Set V) (tree : G.IsTree)
    (con : (G.induce core).Connected) (arc : V → V → Prop)
    (i : BranchIndex (G := G) core) : Direction := by
  classical
  exact if arc (crossing core tree con i).1.val (crossing core tree con i).2.val.val
    then .outward else .inward

@[simp] theorem decompose_inl (core : Set V) (x : core) :
    (decomposeVertices (G := G) core).symm (.inl x) = x.val := rfl

@[simp] theorem decompose_inr (core : Set V) (i : BranchIndex (G := G) core)
    (x : i.supp) :
    (decomposeVertices (G := G) core).symm (.inr ⟨i,x⟩) = x.val.val := rfl

theorem orientedDecomposition (core : Set V) (tree : G.IsTree)
    (con : (G.induce core).Connected) (arc : V → V → Prop)
    (sound : ∀ {x y}, arc x y → G.Adj x y)
    (cover : ∀ {x y}, G.Adj x y → arc x y ∨ arc y x)
    (anti : ∀ {x y}, arc x y → ¬ arc y x)
    (x y : core ⊕ (Σ i : BranchIndex (G := G) core, ↑i.supp)) :
    PatternArc (fun i : BranchIndex (G := G) core => ↑i.supp)
      (fun (u v : core) => arc u.val v.val)
      (fun i (u v : i.supp) => arc u.val.val v.val.val)
      (fun i => (crossing core tree con i).1)
      (fun i => (crossing core tree con i).2)
      (crossingDir core tree con arc) x y ↔
      arc ((decomposeVertices (G := G) core).symm x)
          ((decomposeVertices (G := G) core).symm y) := by
  classical
  rcases x with u | ⟨i,u⟩ <;> rcases y with v | ⟨j,v⟩
  · rfl
  · change (crossingDir core tree con arc j = .outward ∧
      u = (crossing core tree con j).1 ∧ v = (crossing core tree con j).2) ↔ arc u.val v.val.val
    constructor
    · rintro ⟨hg,rfl,rfl⟩
      by_contra h
      simp [crossingDir,h] at hg
    · intro h
      have q := crossing_unique core tree con j u v (sound h)
      have p₁ : u = (crossing core tree con j).1 := congrArg Prod.fst q
      have p₂ : v = (crossing core tree con j).2 := congrArg Prod.snd q
      refine ⟨?_,p₁,p₂⟩
      rw [p₁,p₂] at h
      simp [crossingDir,h]
  · change (crossingDir core tree con arc i = .inward ∧
      u = (crossing core tree con i).2 ∧ v = (crossing core tree con i).1) ↔ arc u.val.val v.val
    constructor
    · rintro ⟨hg,rfl,rfl⟩
      rcases cover (crossing_edge core tree con i) with h | h
      · simp [crossingDir,h] at hg
      · exact h
    · intro h
      have q := crossing_unique core tree con i v u ((sound h).symm)
      have p₁ : v = (crossing core tree con i).1 := congrArg Prod.fst q
      have p₂ : u = (crossing core tree con i).2 := congrArg Prod.snd q
      refine ⟨?_,p₂,p₁⟩
      rw [p₁,p₂] at h
      simp [crossingDir,anti h]
  · change (∃ h : i = j, arc (h ▸ u : j.supp).val.val v.val.val) ↔ arc u.val.val v.val.val
    constructor
    · rintro ⟨rfl,h⟩
      exact h
    · intro h
      have hh : i = j := Classical.byContradiction (fun hne =>
        indexedNoCross core hne u v (sound h))
      subst j
      exact ⟨rfl,h⟩

theorem embeddingEquiv {A B H : Type*} (e : A ≃ B)
    (aArc : A → A → Prop) (bArc : B → B → Prop) (host : H → H → Prop)
    (exactArcs : ∀ x y, bArc x y ↔ aArc (e.symm x) (e.symm y)) :
    (∃ f : A → H, Function.Injective f ∧ ∀ x y, aArc x y → host (f x) (f y)) ↔
    (∃ f : B → H, Function.Injective f ∧ ∀ x y, bArc x y → host (f x) (f y)) := by
  constructor
  · rintro ⟨f,inj,h⟩
    exact ⟨f ∘ e.symm, inj.comp e.symm.injective,
      fun x y a => h _ _ ((exactArcs x y).mp a)⟩
  · rintro ⟨f,inj,h⟩
    refine ⟨f ∘ e, inj.comp e.injective, ?_⟩
    intro x y hxy
    apply h
    apply (exactArcs (e x) (e y)).mpr
    simpa using hxy

#print axioms embeddingEquiv
#print axioms orientedDecomposition
end SumnerTree
