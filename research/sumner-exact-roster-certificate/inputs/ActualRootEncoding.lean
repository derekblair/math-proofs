import ForestAssembly
import MarkedLeafCut
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Finite.Sum

namespace SumnerSignedRoster
open SimpleGraph SumnerTree SumnerMarked
universe u
variable {V : Type u} {G : SimpleGraph V}

private def rootTagEquiv {S : Type*} (p : V) : Option S ≃ ↑(ParentCore p) ⊕ S where
  toFun w := match w with
    | none => .inl ⟨p,rfl⟩
    | some s => .inr s
  invFun w := match w with
    | .inl _ => none
    | .inr s => some s
  left_inv := by
    rintro (_ | _)
    · rfl
    · rfl
  right_inv := by
    rintro (x | s)
    · have hx : x = (⟨p,rfl⟩ : ↑(ParentCore p)) := Subtype.ext x.property
      subst x
      rfl
    · rfl

/-- Replace native component labels by arbitrary explicitly bijective labels. -/
noncomputable def shapeOriginal {I : Type*} (p : V) (idx : I ≃ Component G p) :
    Shape (fun i => ↑(idx i).supp) ≃ V :=
  (rootTagEquiv p).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrLeft idx)).trans
    (decomposeVertices (G := G) (ParentCore p)).symm)

@[simp] theorem shapeOriginal_root {I : Type*} (p : V) (idx : I ≃ Component G p) :
    shapeOriginal p idx none = p := rfl

@[simp] theorem shapeOriginal_branch {I : Type*} (p : V) (idx : I ≃ Component G p)
    (i : I) (x : (idx i).supp) : shapeOriginal p idx (some ⟨i,x⟩) = x.val.val := rfl

noncomputable def orientationSign (p : V) (ht : G.IsTree) (a : V → V → Prop)
    (C : Component G p) : Bool := by
  classical
  exact decide (a p (attachment p ht C).val.val)

theorem sign_out_iff (p : V) (ht : G.IsTree) (a : V → V → Prop) (C : Component G p) :
    orientationSign p ht a C = true ↔ a p (attachment p ht C).val.val := by
  classical
  simp [orientationSign]

theorem sign_in_iff (p : V) (ht : G.IsTree) (a : V → V → Prop)
    (complete : ∀ {x y}, G.Adj x y → a x y ∨ a y x)
    (strict : ∀ {x y}, a x y → ¬ a y x) (C : Component G p) :
    orientationSign p ht a C = false ↔ a (attachment p ht C).val.val p := by
  classical
  rw [orientationSign, decide_eq_false_iff_not]
  exact ⟨fun h => (complete (attachment_adj p ht C)).resolve_left h, strict⟩

abbrev Internal (a : V → V → Prop) {p : V} (C : Component G p) (x y : C.supp) :=
  a x.val.val y.val.val

theorem shapeOriginal_arcs {I : Type*} (p : V) (ht : G.IsTree) (a : V → V → Prop)
    (sound : ∀ {x y}, a x y → G.Adj x y)
    (complete : ∀ {x y}, G.Adj x y → a x y ∨ a y x)
    (strict : ∀ {x y}, a x y → ¬ a y x) (idx : I ≃ Component G p)
    (x y : Shape (fun i => ↑(idx i).supp)) :
    Joined (fun i => orientationSign p ht a (idx i)) (fun i => attachment p ht (idx i))
      (fun i => Internal a (idx i)) x y ↔
    a (shapeOriginal p idx x) (shapeOriginal p idx y) := by
  rcases x with _ | ⟨i,x⟩ <;> rcases y with _ | ⟨j,y⟩
  · exact ⟨False.elim, fun h => G.loopless p (sound h)⟩
  · change (orientationSign p ht a (idx j) = true ∧ y = attachment p ht (idx j)) ↔ a p y.val.val
    rw [sign_out_iff]
    exact ⟨fun ⟨hh,hy⟩ => hy.symm ▸ hh, fun hh => by
      have hy := attachment_unique p ht (idx j) y (sound hh)
      exact ⟨hy ▸ hh,hy⟩⟩
  · change (orientationSign p ht a (idx i) = false ∧ x = attachment p ht (idx i)) ↔ a x.val.val p
    rw [sign_in_iff p ht a complete strict]
    exact ⟨fun ⟨hh,hx⟩ => hx.symm ▸ hh, fun hh => by
      have hx := attachment_unique p ht (idx i) x (sound hh).symm
      exact ⟨hx ▸ hh,hx⟩⟩
  · change (∃ h : i = j, a (h ▸ x : (idx j).supp).val.val y.val.val) ↔ a x.val.val y.val.val
    constructor
    · rintro ⟨rfl,h⟩; exact h
    · intro h
      have hij : i = j := idx.injective (Classical.byContradiction
        (fun hn => indexedNoCross (ParentCore p) hn x y (sound h)))
      subst j
      exact ⟨rfl,h⟩

theorem joined_recode {I : Type*} {X Y : I → Type*} (e : ∀ i, X i ≃ Y i)
    (s : I → Bool) (r : ∀ i, X i) (r' : ∀ i, Y i)
    (hroot : ∀ i, e i (r i) = r' i)
    (a : ∀ i, X i → X i → Prop) (a' : ∀ i, Y i → Y i → Prop)
    (hArc : ∀ i x y, a i x y ↔ a' i (e i x) (e i y)) (x y : Shape X) :
    Joined s r a x y ↔ Joined s r' a'
      (Equiv.optionCongr (Equiv.sigmaCongrRight e) x)
      (Equiv.optionCongr (Equiv.sigmaCongrRight e) y) := by
  rcases x with _ | ⟨i,x⟩ <;> rcases y with _ | ⟨j,y⟩
  · rfl
  · change (s j = true ∧ y = r j) ↔ (s j = true ∧ e j y = r' j)
    rw [← hroot j, Equiv.apply_eq_iff_eq]
  · change (s i = false ∧ x = r i) ↔ (s i = false ∧ e i x = r' i)
    rw [← hroot i, Equiv.apply_eq_iff_eq]
  · change (∃ h : i = j, a j (h ▸ x) y) ↔ (∃ h : i = j, a' j (h ▸ (e i x)) (e j y))
    by_cases h : i = j
    · subst j
      simpa using hArc i x y
    · simp [h]

/-- Complete grammar assembly once each smaller rooted tree is represented. -/
theorem assemble_rooted (p : V) (ht : G.IsTree) (a : V → V → Prop)
    (sound : ∀ {x y}, a x y → G.Adj x y)
    (complete : ∀ {x y}, G.Adj x y → a x y ∨ a y x)
    (strict : ∀ {x y}, a x y → ¬ a y x)
    [Fintype (Component G p)]
    (children : ∀ C : Component G p, ∃ t, ∃ R : Realizes (Internal a C) t,
      R.vertices (attachment p ht C) = root t) :
    ∃ t, ∃ R : Realizes a t, R.vertices p = root t := by
  classical
  choose child repr rootEq using children
  let n := Fintype.card (Component G p)
  let idx : Fin n ≃ Component G p := (Fintype.equivFin _).symm
  let b : Fin n → Bool × Forest := fun i =>
    (orientationSign p ht a (idx i), child (idx i))
  let e := shapeOriginal p idx
  let e' := Equiv.optionCongr
    (Equiv.sigmaCongrRight (fun i => (repr (idx i)).vertices))
  let c := shapeEquiv n b
  let f : V ≃ Vertex (graft n b) := e.symm.trans (e'.trans c)
  refine ⟨graft n b, ⟨f,?_⟩, ?_⟩
  · intro x y
    have h1 := shapeOriginal_arcs p ht a sound complete strict idx (e.symm x) (e.symm y)
    change _ ↔ a (e (e.symm x)) (e (e.symm y)) at h1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    have h2 := joined_recode (fun i => (repr (idx i)).vertices) (fun i => (b i).1)
      (fun i => attachment p ht (idx i)) (fun i => root (b i).2)
      (fun i => rootEq (idx i)) (fun i => Internal a (idx i)) (fun i => Arc (b i).2)
      (fun i => (repr (idx i)).arc_iff) (e.symm x) (e.symm y)
    exact h1.symm.trans (h2.trans (shapeEquiv_arc n b _ _).symm)
  · have hx : e.symm p = none := e.injective (by simp [e])
    change c (e' (e.symm p)) = root (graft n b)
    rw [hx]
    exact shapeEquiv_root n b

/-- Every actual finite rooted oriented tree has a realization in the literal
signed grammar, with an equivalence preserving the selected root and all arcs. -/
theorem actual_finite_root_encoding [Finite V] (p : V) (ht : G.IsTree) (a : V → V → Prop)
    (sound : ∀ {x y}, a x y → G.Adj x y)
    (complete : ∀ {x y}, G.Adj x y → a x y ∨ a y x)
    (strict : ∀ {x y}, a x y → ¬ a y x) :
    ∃ t, ∃ R : Realizes a t, R.vertices p = root t := by
  let Q := fun n : Nat => ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (q : W)
    (T : H.IsTree) (e : W → W → Prop)
    (_ : ∀ {x y}, e x y → H.Adj x y)
    (_ : ∀ {x y}, H.Adj x y → e x y ∨ e y x)
    (_ : ∀ {x y}, e x y → ¬ e y x),
    Nat.card W = n → ∃ t, ∃ E : Realizes e t, E.vertices q = root t
  have all (n : Nat) : Q n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W finite H q T e se ce ae hcard
      letI : Fintype (Component H q) := Fintype.ofFinite _
      apply assemble_rooted q T e se ce ae
      intro C
      have lt : Nat.card ↑C.supp < n := (component_order_lt (G := H) q C).trans_eq hcard
      exact ih _ lt C.supp C.toSimpleGraph (attachment q T C) (rooted_component_tree q T C)
        (Internal e C) (fun h => se h) (fun h => ce h) (fun h => ae h) rfl
  exact all _ V G p ht a sound complete strict rfl

instance vertex_finite (t : Forest) : Finite (Vertex t) := by
  induction t with
  | nil => exact (inferInstance : Finite Unit)
  | cons s c d hc hd =>
    letI hfc : Finite (Vertex c) := hc
    letI hfd : Finite (Vertex d) := hd
    exact (inferInstance : Finite (Vertex c ⊕ Vertex d))

theorem vertex_card_eq_order (t : Forest) : Nat.card (Vertex t) = order t := by
  induction t with
  | nil => simp [Vertex, order, links]
  | cons s c d hc hd =>
    change Nat.card (Vertex c ⊕ Vertex d) = order (.cons s c d)
    rw [Nat.card_sum, hc, hd]
    simp [order, links]
    omega

/-- The abstract syntax has the correct numerical size index for the packer.
The integer is a literal rooted code, without a minimal or sorted assertion. -/
theorem actual_packed_root_encoding [Finite V] (p : V) (ht : G.IsTree) (a : V → V → Prop)
    (sound : ∀ {x y}, a x y → G.Adj x y)
    (complete : ∀ {x y}, G.Adj x y → a x y ∨ a y x)
    (strict : ∀ {x y}, a x y → ¬ a y x) :
    ∃ k t, decodePacked (Nat.card V) k = some t ∧
      ∃ R : Realizes a t, R.vertices p = root t := by
  obtain ⟨t,R,h⟩ := actual_finite_root_encoding p ht a sound complete strict
  have e : Nat.card V = order t := (Nat.card_congr R.vertices).trans (vertex_card_eq_order t)
  refine ⟨pack (word t), t, ?_, R, h⟩
  rw [e]
  exact decode_order_packed t

/-- Completeness in the raw finite key space. This does not assert that
every representative survives any particular optimized enumeration. -/
theorem actual_in_finite_root_key_space [Finite V] (p : V) (ht : G.IsTree) (a : V → V → Prop)
    (sound : ∀ {x y}, a x y → G.Adj x y)
    (complete : ∀ {x y}, G.Adj x y → a x y ∨ a y x)
    (strict : ∀ {x y}, a x y → ¬ a y x) :
    ∃ k : Fin (2 ^ (3 * Nat.card V - 1)), ∃ t,
      decodePacked (Nat.card V) k.val = some t ∧
      ∃ R : Realizes a t, R.vertices p = root t := by
  obtain ⟨k,t,h,R,hr⟩ := actual_packed_root_encoding p ht a sound complete strict
  have hb : k < 2 ^ (3 * Nat.card V - 1) := by
    unfold decodePacked at h
    split at h
    · assumption
    · contradiction
  exact ⟨⟨k,hb⟩,t,h,R,hr⟩

#print axioms actual_in_finite_root_key_space
#print axioms vertex_card_eq_order
#print axioms actual_packed_root_encoding
#print axioms assemble_rooted
#print axioms actual_finite_root_encoding
end SumnerSignedRoster
