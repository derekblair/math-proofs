import Mathlib

namespace IntervalStarHasse

variable {K : ℕ} {E : Type*}

inductive Node (K : ℕ) (E : Type*) (P : E → Type*) (D : Fin K → Type*) : Type _
  | anchor (i : Fin K)
  | root (e : E)
  | pred (e : E) (leaf : P e)
  | dummy (i : Fin K) (leaf : D i)

variable {P : E → Type*} {D : Fin K → Type*}

inductive Generator (src : E → Fin K) (dst : E → Option (Fin K)) :
    Node K E P D → Node K E P D → Prop
  | anchorNext (i : ℕ) (hi : i+1 < K) :
      Generator src dst (.anchor ⟨i, by omega⟩) (.anchor ⟨i+1,hi⟩)
  | enters (e : E) :
      Generator src dst (.anchor (src e)) (.root e)
  | exits (e : E) (j : Fin K) (hj : dst e = some j) :
      Generator src dst (.root e) (.anchor j)
  | ownPred (e : E) (l : P e) :
      Generator src dst (.pred e l) (.root e)
  | dummyIn (i : Fin K) (l : D i) :
      Generator src dst (.dummy i l) (.anchor i)

def rank (src : E → Fin K) : Node K E P D → ℕ
  | .anchor i => 2*i.val+2
  | .root e => 2*(src e).val+3
  | .pred .. | .dummy .. => 1

theorem generatorRank (src : E → Fin K) (dst : E → Option (Fin K))
    (h : ∀ e j, dst e = some j → src e < j)
    {u v : Node K E P D} (hgen : Generator src dst u v) :
    rank src u < rank src v := by
  cases hgen with
  | anchorNext i hi => simp [rank]
  | enters e => simp [rank]
  | exits e j hj =>
    have hij : (src e).val < j.val := h e j hj
    simp [rank]
    omega
  | ownPred e l => simp [rank]
  | dummyIn i l => simp [rank]

theorem pathRank (src : E → Fin K) (dst : E → Option (Fin K))
    (h : ∀ e j, dst e = some j → src e < j)
    {u v : Node K E P D} (path : Relation.TransGen (Generator src dst) u v) :
    rank src u < rank src v := by
  induction path with
  | single hgen => exact generatorRank src dst h hgen
  | tail _ hgen ih => exact lt_trans ih (generatorRank src dst h hgen)

def Cover (src : E → Fin K) (dst : E → Option (Fin K))
    (u v : Node K E P D) : Prop :=
  Relation.TransGen (Generator src dst) u v ∧
    ¬ ∃ w, Relation.TransGen (Generator src dst) u w ∧
           Relation.TransGen (Generator src dst) w v

theorem coverIsGenerator {src : E → Fin K} {dst : E → Option (Fin K)}
    {u v : Node K E P D} (cov : Cover src dst u v) : Generator src dst u v := by
  rcases cov with ⟨path, no⟩
  cases path with
  | single g => exact g
  | tail pq qr => exact False.elim (no ⟨_, pq, .single qr⟩)

def IsAnchor : Node K E P D → Prop
  | .anchor _ => True
  | _ => False

/-- Finite modulator, independent of finiteness of the other node types. -/
noncomputable def anchors : Finset (Node K E P D) :=
  Finset.univ.map ⟨Node.anchor, by intro a b e; cases e; rfl⟩

theorem anchors_card : (anchors (K := K) (E := E) (P := P) (D := D)).card = K := by
  simp [anchors]

theorem mem_anchors {u : Node K E P D} : u ∈ anchors ↔ IsAnchor u := by
  classical
  simp only [anchors, Finset.mem_map, Finset.mem_univ, true_and]
  cases u <;> simp [IsAnchor]
  exact ⟨_,rfl⟩

/-- Directed private leaf-to-own-root edge relation. -/
inductive OwnStar : Node K E P D → Node K E P D → Prop
  | predRoot (e : E) (l : P e) : OwnStar (.pred e l) (.root e)

theorem nonanchor_cover_only_private {src : E → Fin K} {dst : E → Option (Fin K)}
    {u v : Node K E P D} (hu : ¬ IsAnchor u) (hv : ¬ IsAnchor v)
    (cov : Cover src dst u v) : OwnStar u v := by
  cases coverIsGenerator cov with
  | anchorNext _ _ => exact False.elim (hu True.intro)
  | enters _ => exact False.elim (hu True.intro)
  | exits _ _ _ => exact False.elim (hv True.intro)
  | ownPred e l => exact .predRoot e l
  | dummyIn _ _ => exact False.elim (hv True.intro)

theorem pathFromPrivate {src : E → Fin K} {dst : E → Option (Fin K)}
    {e : E} {l : P e} {v : Node K E P D}
    (path : Relation.TransGen (Generator src dst) (.pred e l) v) :
    v = .root e ∨ Relation.TransGen (Generator src dst) (.root e) v := by
  induction path with
  | single g =>
    cases g
    exact Or.inl rfl
  | tail _ g ih =>
    rcases ih with rfl | h
    · exact Or.inr (.single g)
    · exact Or.inr (.tail h g)

theorem private_is_cover {src : E → Fin K} {dst : E → Option (Fin K)}
    (h : ∀ e j, dst e = some j → src e < j)
    (e : E) (l : P e) : Cover src dst (.pred e l : Node K E P D) (.root e) := by
  refine ⟨.single (.ownPred e l), ?_⟩
  rintro ⟨w,h₁,h₂⟩
  rcases pathFromPrivate h₁ with rfl | hw
  · exact (lt_irrefl _ (pathRank src dst h h₂))
  · exact (lt_irrefl _ (pathRank src dst h (hw.trans h₂)))

/-- Exactly the disjoint private stars remain after deleting the K anchors.
The dummy vertices and roots with no private predecessors are isolated. -/
theorem deletedHasse_exact {src : E → Fin K} {dst : E → Option (Fin K)}
    (h : ∀ e j, dst e = some j → src e < j)
    {u v : Node K E P D} :
    (¬ u ∈ anchors ∧ ¬ v ∈ anchors ∧ (Cover src dst u v ∨ Cover src dst v u)) ↔
      OwnStar u v ∨ OwnStar v u := by
  simp only [mem_anchors]
  constructor
  · rintro ⟨hu,hv,hc|hc⟩
    · exact Or.inl (nonanchor_cover_only_private hu hv hc)
    · exact Or.inr (nonanchor_cover_only_private hv hu hc)
  · rintro (hs|hs)
    · cases hs with
      | predRoot e l =>
        exact ⟨id,id,Or.inl (private_is_cover h e l)⟩
    · cases hs with
      | predRoot e l =>
        exact ⟨id,id,Or.inr (private_is_cover h e l)⟩

end IntervalStarHasse

#print axioms IntervalStarHasse.anchors_card
#print axioms IntervalStarHasse.coverIsGenerator
#print axioms IntervalStarHasse.deletedHasse_exact
