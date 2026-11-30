import RootIsoFibers
import ActualRootEncoding
import Mathlib.Data.Nat.Lattice

namespace SumnerUnrooted
open SimpleGraph SumnerSignedRoster
universe u v w

def Reverse {V : Type*} (a : V → V → Prop) : V → V → Prop := fun x y => a y x

structure OrientedTree (V : Type*) where
  graph : SimpleGraph V
  tree : graph.IsTree
  arcs : V → V → Prop
  sound : ∀ {x y}, arcs x y → graph.Adj x y
  cover : ∀ {x y}, graph.Adj x y → arcs x y ∨ arcs y x
  antisym : ∀ {x y}, arcs x y → ¬ arcs y x

def OrientedTree.reverse {V : Type*} (T : OrientedTree V) : OrientedTree V where
  graph := T.graph
  tree := T.tree
  arcs := Reverse T.arcs
  sound h := (T.sound h).symm
  cover h := (T.cover h).symm
  antisym h := T.antisym h

def OrientedTree.mode {V : Type*} (T : OrientedTree V) : Bool → OrientedTree V
  | false => T
  | true => T.reverse

structure DirIso {V : Type*} {W : Type*} (a : V → V → Prop) (b : W → W → Prop) where
  e : V ≃ W
  arc_iff : ∀ x y, a x y ↔ b (e x) (e y)

def DirIso.symm {V : Type*} {W : Type*} {a : V → V → Prop} {b : W → W → Prop}
    (F : DirIso a b) : DirIso b a :=
  ⟨F.e.symm, fun x y => by simpa using (F.arc_iff (F.e.symm x) (F.e.symm y)).symm⟩

def DirIso.reverse {V : Type*} {W : Type*} {a : V → V → Prop} {b : W → W → Prop}
    (F : DirIso a b) : DirIso (Reverse a) (Reverse b) :=
  ⟨F.e, fun x y => F.arc_iff y x⟩

/-- Oriented tree isomorphism preserves the underlying adjacency even
when one side's arcs are reversed. -/
def DirIso.graphIso {V : Type*} {W : Type*} {T : OrientedTree V} {U : OrientedTree W}
    (F : DirIso T.arcs U.arcs) : T.graph ≃g U.graph where
  toEquiv := F.e
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      rcases U.cover h with h | h
      · exact T.sound ((F.arc_iff x y).mpr h)
      · exact (T.sound ((F.arc_iff y x).mpr h)).symm
    · intro h
      rcases T.cover h with h | h
      · exact U.sound ((F.arc_iff x y).mp h)
      · exact (U.sound ((F.arc_iff y x).mp h)).symm

noncomputable def chosenTerm {V : Type*} [Finite V] (T : OrientedTree V) (p : V) : Forest :=
  Classical.choose (actual_finite_root_encoding p T.tree T.arcs T.sound T.cover T.antisym)

noncomputable def chosenModel {V : Type*} [Finite V] (T : OrientedTree V) (p : V) :
    Realizes T.arcs (chosenTerm T p) :=
  Classical.choose (Classical.choose_spec
    (actual_finite_root_encoding p T.tree T.arcs T.sound T.cover T.antisym))

theorem chosenRoot {V : Type*} [Finite V] (T : OrientedTree V) (p : V) :
    (chosenModel T p).vertices p = root (chosenTerm T p) :=
  Classical.choose_spec (Classical.choose_spec
    (actual_finite_root_encoding p T.tree T.arcs T.sound T.cover T.antisym))

noncomputable def rootKey {V : Type*} [Finite V] (T : OrientedTree V) (p : V) : Nat :=
  pack (word (normalize (chosenTerm T p)))

theorem rootKey_eq_iff {V : Type*} {W : Type*} [Finite V] [Finite W]
    (T : OrientedTree V) (U : OrientedTree W) (p : V) (q : W) :
    rootKey T p = rootKey U q ↔ ∃ e : DirIso T.arcs U.arcs, e.e p = q := by
  let A := chosenModel T p
  let B := chosenModel U q
  rw [rootKey, rootKey, normalized_key_iff_rooted_directed_iso]
  constructor
  · rintro ⟨R⟩
    let E := A.vertices.trans (R.vertices.trans B.vertices.symm)
    refine ⟨⟨E, ?_⟩,?_⟩
    · intro x y
      refine (A.arc_iff x y).trans ((R.arc_iff _ _).trans ?_)
      simpa only [Equiv.apply_symm_apply] using
        (B.arc_iff (B.vertices.symm (R.vertices (A.vertices x)))
          (B.vertices.symm (R.vertices (A.vertices y)))).symm
    · change B.vertices.symm (R.vertices (A.vertices p)) = q
      rw [chosenRoot T p, R.at_root, ← chosenRoot U q, Equiv.symm_apply_apply]
  · intro ⟨F,hF⟩
    let E := A.vertices.symm.trans (F.e.trans B.vertices)
    refine ⟨⟨E,?_,?_⟩⟩
    · change B.vertices (F.e (A.vertices.symm (root (chosenTerm T p)))) = root (chosenTerm U q)
      rw [← chosenRoot T p, Equiv.symm_apply_apply, hF, chosenRoot U q]
    · intro x y
      have hA := A.arc_iff (A.vertices.symm x) (A.vertices.symm y)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hA
      exact hA.symm.trans ((F.arc_iff _ _).trans (B.arc_iff _ _))

/-- A selected unrooted orbit is the finite-key minimum over both signs and
all roots allowed by the supplied root predicate. -/
def keySet {V : Type*} [Finite V] (T : OrientedTree V) (selected : V → Prop) : Set Nat :=
  { k | ∃ (s : Bool) (p : V), selected p ∧ rootKey (T.mode s) p = k }

noncomputable def selectedKey {V : Type*} [Finite V] (T : OrientedTree V) (S : V → Prop) : Nat :=
  sInf (keySet T S)

theorem selectedKey_attains {V : Type*} [Finite V] (T : OrientedTree V) (S : V → Prop)
    (h : ∃ p, S p) : selectedKey T S ∈ keySet T S := by
  obtain ⟨p,hp⟩ := h
  exact Nat.sInf_mem ⟨rootKey T p, false, p, hp, rfl⟩

abbrev IsoOrReverse {V W : Type*} (T : OrientedTree V) (U : OrientedTree W) :=
  Nonempty (DirIso T.arcs U.arcs) ∨ Nonempty (DirIso T.arcs (Reverse U.arcs))

private theorem modes_imp {V W : Type*} {T : OrientedTree V} {U : OrientedTree W}
    (s t : Bool) (e : DirIso (T.mode s).arcs (U.mode t).arcs) : IsoOrReverse T U := by
  cases s <;> cases t
  · exact Or.inl ⟨e⟩
  · exact Or.inr ⟨e⟩
  · exact Or.inr ⟨e.reverse⟩
  · exact Or.inl ⟨e.reverse⟩

theorem equal_selectedKey_imp {V W : Type*} [Finite V] [Finite W]
    (T : OrientedTree V) (U : OrientedTree W) (S : V → Prop) (Q : W → Prop)
    (hS : ∃ p, S p) (hQ : ∃ q, Q q)
    (h : selectedKey T S = selectedKey U Q) : IsoOrReverse T U := by
  obtain ⟨s,p,_,hs⟩ := selectedKey_attains T S hS
  obtain ⟨t,q,_,ht⟩ := selectedKey_attains U Q hQ
  have he := (rootKey_eq_iff (T.mode s) (U.mode t) p q).mp (hs.trans (h.trans ht.symm))
  exact modes_imp s t he.choose

def DirIso.modeSame {V W : Type*} {T : OrientedTree V} {U : OrientedTree W}
    (e : DirIso T.arcs U.arcs) (s : Bool) : DirIso (T.mode s).arcs (U.mode s).arcs :=
  match s with
  | false => e
  | true => e.reverse

def DirIso.modeOpp {V W : Type*} {T : OrientedTree V} {U : OrientedTree W}
    (e : DirIso T.arcs (Reverse U.arcs)) (s : Bool) : DirIso (T.mode s).arcs (U.mode (!s)).arcs :=
  match s with
  | false => e
  | true => e.reverse

@[simp] theorem DirIso.modeSame_e {V W : Type*} {T : OrientedTree V} {U : OrientedTree W}
    (e : DirIso T.arcs U.arcs) (s : Bool) : (e.modeSame s).e = e.e := by cases s <;> rfl

@[simp] theorem DirIso.modeOpp_e {V W : Type*} {T : OrientedTree V} {U : OrientedTree W}
    (e : DirIso T.arcs (Reverse U.arcs)) (s : Bool) : (e.modeOpp s).e = e.e := by cases s <;> rfl

/-- Membership transports in either direction when a root-selection
criterion is invariant under all underlying graph isomorphisms. -/
theorem same_modes_keySet_eq {V W : Type*} [Finite V] [Finite W]
    {T : OrientedTree V} {U : OrientedTree W} {S : V → Prop} {Q : W → Prop}
    (F : DirIso T.arcs U.arcs) (inv : ∀ p, S p ↔ Q (F.e p)) :
    keySet T S = keySet U Q := by
  ext k
  constructor
  · rintro ⟨s,p,hp,hk⟩
    have h := (rootKey_eq_iff (T.mode s) (U.mode s) p (F.e p)).mpr
      ⟨F.modeSame s, by simp⟩
    exact ⟨s,F.e p,(inv p).mp hp,h.symm.trans hk⟩
  · rintro ⟨s,q,hq,hk⟩
    let p := F.e.symm q
    have e : F.e p = q := F.e.apply_symm_apply q
    have h := (rootKey_eq_iff (T.mode s) (U.mode s) p q).mpr
      ⟨F.modeSame s, by simpa using e⟩
    exact ⟨s,p,(inv p).mpr (e.symm ▸ hq),h.trans hk⟩

theorem opposite_modes_keySet_eq {V W : Type*} [Finite V] [Finite W]
    {T : OrientedTree V} {U : OrientedTree W} {S : V → Prop} {Q : W → Prop}
    (F : DirIso T.arcs (Reverse U.arcs)) (inv : ∀ p, S p ↔ Q (F.e p)) :
    keySet T S = keySet U Q := by
  ext k
  constructor
  · rintro ⟨s,p,hp,hk⟩
    have h := (rootKey_eq_iff (T.mode s) (U.mode (!s)) p (F.e p)).mpr
      ⟨F.modeOpp s, by simp⟩
    exact ⟨!s,F.e p,(inv p).mp hp,h.symm.trans hk⟩
  · rintro ⟨s,q,hq,hk⟩
    let p := F.e.symm q
    have e : F.e p = q := F.e.apply_symm_apply q
    have h := (rootKey_eq_iff (T.mode (!s)) (U.mode s) p q).mpr
      ⟨by simpa only [Bool.not_not] using F.modeOpp (!s), by cases s <;> exact e⟩
    exact ⟨!s,p,(inv p).mpr (e.symm ▸ hq),h.trans hk⟩

theorem selectedKey_iff_iso_reverse {V W : Type*} [Finite V] [Finite W]
    (T : OrientedTree V) (U : OrientedTree W) (S : V → Prop) (Q : W → Prop)
    (hS : ∃ p, S p) (hQ : ∃ q, Q q)
    (inv : ∀ (e : T.graph ≃g U.graph) p, S p ↔ Q (e p)) :
    selectedKey T S = selectedKey U Q ↔ IsoOrReverse T U := by
  refine ⟨equal_selectedKey_imp T U S Q hS hQ, ?_⟩
  intro h
  rcases h with h | h
  · obtain ⟨F⟩ := h
    have e := same_modes_keySet_eq F (inv F.graphIso)
    exact congrArg sInf e
  · obtain ⟨F⟩ := h
    let E : DirIso T.arcs U.reverse.arcs := F
    have e := opposite_modes_keySet_eq F (inv E.graphIso)
    exact congrArg sInf e

noncomputable def canonicalKey {V : Type*} [Finite V] (T : OrientedTree V) : Nat :=
  selectedKey T (fun _ => True)

/-- The minimum over every root and both signs is an exact unrooted
directed-isomorphism/reversal invariant. -/
theorem canonicalKey_iff_iso_reverse {V W : Type*} [Finite V] [Finite W]
    (T : OrientedTree V) (U : OrientedTree W) :
    canonicalKey T = canonicalKey U ↔ IsoOrReverse T U := by
  obtain ⟨p⟩ := T.tree.isConnected.nonempty
  obtain ⟨q⟩ := U.tree.isConnected.nonempty
  exact selectedKey_iff_iso_reverse T U _ _ ⟨p,trivial⟩ ⟨q,trivial⟩ (by simp)

#print axioms rootKey_eq_iff
#print axioms DirIso.graphIso
#print axioms selectedKey_iff_iso_reverse
#print axioms canonicalKey_iff_iso_reverse
end SumnerUnrooted
