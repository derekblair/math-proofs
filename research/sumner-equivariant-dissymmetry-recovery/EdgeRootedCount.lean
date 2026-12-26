import MarkedEdgeCut

open scoped Sym2
namespace SumnerSignedRoster
open SumnerUnrooted SimpleGraph
variable {V W : Type*}

def joinDirIso {A B C : Type*} {a : A → A → Prop} {b : B → B → Prop} {c : C → C → Prop}
    (f : DirIso a b) (g : DirIso b c) : DirIso a c :=
  ⟨f.e.trans g.e,fun x y => (f.arc_iff x y).trans (g.arc_iff _ _)⟩

/-- Glue two directed rooted isomorphisms across a single marked arc. -/
noncomputable def markedArcIso_of_sides (T : OrientedTree V) (U : OrientedTree W)
    {x y : V} {z w : W} (ht : T.arcs x y) (hu : U.arcs z w)
    (l : DirIso (edgeSideOrientation T x y x).arcs (edgeSideOrientation U z w z).arcs)
    (r : DirIso (edgeSideOrientation T x y y).arcs (edgeSideOrientation U z w w).arcs)
    (hl : l.e ⟨x,Reachable.refl x⟩ = ⟨z,Reachable.refl z⟩)
    (hr : r.e ⟨y,Reachable.refl y⟩ = ⟨w,Reachable.refl w⟩) :
    {e : DirIso T.arcs U.arcs // e.e x = z ∧ e.e y = w} := by
  let S := edgeSplitEquiv T.tree (T.sound ht)
  let M := Equiv.sumCongr l.e r.e
  let P := edgeSplitEquiv U.tree (U.sound hu)
  let E := S.trans (M.trans P.symm)
  have left (a : edgeSide T.graph x y x) : E a.val = (l.e a).val := by
    change E (S.symm (.inl a)) = _
    rw [show E (S.symm (.inl a)) = P.symm (M (.inl a)) by simp [E]]
    rfl
  have right (a : edgeSide T.graph x y y) : E a.val = (r.e a).val := by
    change E (S.symm (.inr a)) = _
    rw [show E (S.symm (.inr a)) = P.symm (M (.inr a)) by simp [E]]
    rfl
  have ex : E x = z := (left ⟨x,Reachable.refl x⟩).trans (congrArg Subtype.val hl)
  have ey : E y = w := (right ⟨y,Reachable.refl y⟩).trans (congrArg Subtype.val hr)
  refine ⟨⟨E,?_⟩,ex,ey⟩
  intro a b
  rcases edgeCut_sides_cover T.tree x y a with ha | ha <;>
    rcases edgeCut_sides_cover T.tree x y b with hb | hb
  · rw [left ⟨a,ha⟩,left ⟨b,hb⟩]
    exact l.arc_iff ⟨a,ha⟩ ⟨b,hb⟩
  · constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := edgeCut_adj_cross T.tree (T.sound ht) ha hb (T.sound h)
      simpa only [ex,ey] using hu
    · intro h
      have ha' : E a ∈ edgeSide U.graph z w z := left ⟨a,ha⟩ ▸ (l.e ⟨a,ha⟩).property
      have hb' : E b ∈ edgeSide U.graph z w w := right ⟨b,hb⟩ ▸ (r.e ⟨b,hb⟩).property
      obtain ⟨hae,hbe⟩ := edgeCut_adj_cross U.tree (U.sound hu) ha' hb' (U.sound h)
      have ax := E.injective (hae.trans ex.symm)
      have by' := E.injective (hbe.trans ey.symm)
      simpa only [ax,by'] using ht
  · constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := edgeCut_adj_cross T.tree (T.sound ht) hb ha (T.sound h).symm
      exact False.elim (T.antisym ht h)
    · intro h
      have ha' : E a ∈ edgeSide U.graph z w w := right ⟨a,ha⟩ ▸ (r.e ⟨a,ha⟩).property
      have hb' : E b ∈ edgeSide U.graph z w z := left ⟨b,hb⟩ ▸ (l.e ⟨b,hb⟩).property
      obtain ⟨hbe,hae⟩ := edgeCut_adj_cross U.tree (U.sound hu) hb' ha' (U.sound h).symm
      rw [hae,hbe] at h
      exact False.elim (U.antisym hu h)
  · rw [right ⟨a,ha⟩,right ⟨b,hb⟩]
    exact r.arc_iff ⟨a,ha⟩ ⟨b,hb⟩

/-- A fixed edge-rooted class has a rooted syntax key of exactly half order. -/
theorem fixedEdge_half_key_mem [Finite V] (T : OrientedTree V) {x y : V}
    (hxy : T.arcs x y) (e : DirIso T.arcs (Reverse T.arcs))
    (fixed : s(e.e x,e.e y) = s(x,y)) {n : Nat} (hs : Nat.card V = 2 * n) :
    rootKey (edgeSideOrientation T x y x) ⟨x,Reachable.refl x⟩ ∈ rootedKeyRoster n := by
  have he := reversal_fixed_edge_has_half_size T hxy e fixed
  have hn : Nat.card (edgeSide T.graph x y x) = n := by omega
  simpa only [hn] using actual_rootKey_mem (edgeSideOrientation T x y x) ⟨x,Reachable.refl x⟩

/-- The half key is injective on fixed edge-rooted isomorphism classes.
The head-side map is forced up to rooted isomorphism by conjugacy. -/
theorem fixedEdge_half_key_injective [Finite V] [Finite W]
    (T : OrientedTree V) (U : OrientedTree W) {x y : V} {z w : W}
    (ht : T.arcs x y) (hu : U.arcs z w)
    (et : DirIso T.arcs (Reverse T.arcs)) (ft : s(et.e x,et.e y) = s(x,y))
    (eu : DirIso U.arcs (Reverse U.arcs)) (fu : s(eu.e z,eu.e w) = s(z,w))
    (key : rootKey (edgeSideOrientation T x y x) ⟨x,Reachable.refl x⟩ =
      rootKey (edgeSideOrientation U z w z) ⟨z,Reachable.refl z⟩) :
    ∃ e : DirIso T.arcs U.arcs, e.e x = z ∧ e.e y = w := by
  obtain ⟨l,hl⟩ := (rootKey_eq_iff _ _ _ _).mp key
  obtain ⟨a,ha⟩ := fixedEdge_conjugate T ht et ft
  obtain ⟨b,hb⟩ := fixedEdge_conjugate U hu eu fu
  let r := joinDirIso a.symm.reverse (joinDirIso l.reverse b.reverse)
  have hr : r.e ⟨y,Reachable.refl y⟩ = ⟨w,Reachable.refl w⟩ := by
    change b.e (l.e (a.e.symm ⟨y,Reachable.refl y⟩)) = _
    rw [← ha, Equiv.symm_apply_apply, hl,hb]
  obtain ⟨e,he⟩ := markedArcIso_of_sides T U ht hu l r hl hr
  exact ⟨e,he⟩

/-- A finite nonredundant family of actual even-order, reversal-fixed
edge marks is no larger than the half-order rooted roster. No cardinal
claim is made about a family containing repeated isomorphism classes. -/
theorem fixedEdge_family_card_le {I : Type*} [Fintype I] [Finite V] {n : Nat}
    (T : I → OrientedTree V) (x y : I → V) (size : Nat.card V = 2*n)
    (arcs : ∀ i, (T i).arcs (x i) (y i))
    (rev : ∀ i, DirIso (T i).arcs (Reverse (T i).arcs))
    (fixed : ∀ i, s((rev i).e (x i),(rev i).e (y i)) = s(x i,y i))
    (unique : ∀ i j, (∃ e : DirIso (T i).arcs (T j).arcs,
      e.e (x i) = x j ∧ e.e (y i) = y j) → i = j) :
    Fintype.card I ≤ (rootedKeyRoster n).card := by
  classical
  let f (i : I) : ↑(rootedKeyRoster n) :=
    ⟨rootKey (edgeSideOrientation (T i) (x i) (y i) (x i)) ⟨x i,Reachable.refl _⟩,
      fixedEdge_half_key_mem (T i) (arcs i) (rev i) (fixed i) size⟩
  have inj : Function.Injective f := fun {i j} h => unique i j
    (fixedEdge_half_key_injective (T i) (T j) (arcs i) (arcs j)
      (rev i) (fixed i) (rev j) (fixed j) (congrArg Subtype.val h))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

#print axioms markedArcIso_of_sides
#print axioms fixedEdge_half_key_mem
#print axioms fixedEdge_half_key_injective
#print axioms fixedEdge_family_card_le
end SumnerSignedRoster
