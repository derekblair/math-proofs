import MathProofs.KotzigProduct.Rho

/-! One shared core and a disjoint set of nonroot vertices for each slot. -/
namespace KotzigProduct
open SimpleGraph Function

variable {A V I : Type*}

abbrev Vertex (A I : Type*) {V : Type*} (r : V) := A ⊕ (I × {v : V // v ≠ r})

/-- Position of a vertex in copy `i`. Its root is identified with `a i`. -/
noncomputable def place (r : V) (a : I → A) (i : I) (v : V) : Vertex A I r := by
  classical
  exact if h : v = r then .inl (a i) else .inr (i,⟨v,h⟩)

@[simp] theorem place_root (r : V) (a : I → A) (i : I) : place r a i r = .inl (a i) := by
  simp [place]

theorem place_other {r v : V} (a : I → A) (i : I) (h : v ≠ r) :
    place r a i v = .inr (i,⟨v,h⟩) := by simp [place,h]

def base (r : V) : Vertex A I r → V
  | .inl _ => r
  | .inr (_,v) => v.val

@[simp] theorem base_place (r : V) (a : I → A) (i : I) (v : V) :
    base r (place r a i v) = v := by
  by_cases h : v = r
  · subst v; rw [place_root]; rfl
  · rw [place_other a i h]; rfl

theorem place_injective (r : V) (a : I → A) (i : I) : Injective (place r a i) :=
  LeftInverse.injective (g := base r) (base_place r a i)

theorem place_eq_iff (r : V) (a : I → A) (i j : I) (v w : V) :
    place r a i v = place r a j w ↔ v = w ∧ (i = j ∨ (v = r ∧ a i = a j)) := by
  constructor
  · intro h
    have eq : v = w := by simpa only [base_place] using congrArg (base r) h
    subst w
    by_cases hv : v = r
    · subst v
      rw [place_root,place_root] at h
      exact ⟨rfl,.inr ⟨rfl,Sum.inl.inj h⟩⟩
    · rw [place_other a i hv,place_other a j hv] at h
      exact ⟨rfl,.inl (Prod.mk.inj (Sum.inr.inj h)).1⟩
  · rintro ⟨rfl,rfl | ⟨rfl,h⟩⟩
    · rfl
    · rw [place_root,place_root,h]

/-- The edges are exactly the core edges and the edges of the placed copies. -/
def attach (S : SimpleGraph A) (T : SimpleGraph V) (r : V) (a : I → A) :
    SimpleGraph (Vertex A I r) where
  Adj x y := (∃ d : S.Dart, x = .inl d.fst ∧ y = .inl d.snd) ∨
    ∃ i, ∃ d : T.Dart, x = place r a i d.fst ∧ y = place r a i d.snd
  symm := by
    constructor
    rintro _ _ (⟨d,rfl,rfl⟩ | ⟨i,d,rfl,rfl⟩)
    · exact .inl ⟨d.symm,rfl,rfl⟩
    · exact .inr ⟨i,d.symm,rfl,rfl⟩
  loopless := by
    constructor
    rintro _ (⟨d,rfl,h⟩ | ⟨i,d,rfl,h⟩)
    · exact d.fst_ne_snd (Sum.inl.inj h)
    · exact d.fst_ne_snd (place_injective r a i h)

variable (S : SimpleGraph A) (T : SimpleGraph V) (r : V) (a : I → A)

noncomputable def coreHom : S →g attach S T r a :=
  ⟨Sum.inl,fun {x y} h => .inl ⟨⟨(x,y),h⟩,rfl,rfl⟩⟩

noncomputable def copyHom (i : I) : T →g attach S T r a :=
  ⟨place r a i,fun {x y} h => .inr ⟨i,⟨(x,y),h⟩,rfl,rfl⟩⟩

noncomputable def liftDart : S.Dart ⊕ (I × T.Dart) → (attach S T r a).Dart
  | .inl d => ⟨(.inl d.fst,.inl d.snd),.inl ⟨d,rfl,rfl⟩⟩
  | .inr (i,d) => ⟨(place r a i d.fst,place r a i d.snd),.inr ⟨i,d,rfl,rfl⟩⟩

theorem liftDart_surjective : Surjective (liftDart S T r a) := by
  rintro ⟨⟨x,y⟩,h⟩
  change (attach S T r a).Adj x y at h
  rcases h with ⟨d,rfl,rfl⟩ | ⟨i,d,rfl,rfl⟩
  · exact ⟨.inl d,rfl⟩
  · exact ⟨.inr (i,d),rfl⟩

variable {S T} in
theorem attach_connected (hs : S.Connected) (ht : T.Connected) :
    (attach S T r a).Connected := by
  obtain ⟨s⟩ := hs.nonempty
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl s,?_⟩
  have core (v : A) : (attach S T r a).Reachable (.inl s) (.inl v) :=
    (hs.preconnected s v).map (coreHom S T r a)
  rintro (v | ⟨i,v⟩)
  · exact core v
  · apply (core (a i)).trans
    have path := (ht.preconnected r v.val).map (copyHom S T r a i)
    change (attach S T r a).Reachable (place r a i r) (place r a i v.val) at path
    rwa [place_root,place_other a i v.property] at path

variable {S T} in
theorem attach_tree [Finite A] [Finite V] [Finite I] (hs : S.IsTree) (ht : T.IsTree)
    (count : Nat.card (attach S T r a).edgeSet =
      Nat.card S.edgeSet + Nat.card I * Nat.card T.edgeSet) : (attach S T r a).IsTree := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite V
  let := Fintype.ofFinite I
  have cs := (isTree_iff_connected_and_card.mp hs).2
  have ct := (isTree_iff_connected_and_card.mp ht).2
  have cv : Nat.card {v : V // v ≠ r} = Nat.card T.edgeSet :=
    Nat.add_right_cancel ((except_card r).trans ct.symm)
  refine isTree_iff_connected_and_card.mpr ⟨attach_connected r a hs.connected ht.connected,?_⟩
  rw [count, Nat.card_sum, Nat.card_prod, cv, ← cs]
  omega

end KotzigProduct
