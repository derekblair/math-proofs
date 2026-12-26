import RootNormalize
import Mathlib.Logic.Relation
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin

namespace SumnerSignedRoster
open Relation

abbrev Both {X : Type*} (a : X → X → Prop) (x y : X) : Prop := a x y ∨ a y x

private theorem reach_map {X Y : Type*} {a : X → X → Prop} {b : Y → Y → Prop}
    (f : X → Y) (h : ∀ x y, a x y → b (f x) (f y)) {x y : X}
    (r : ReflTransGen a x y) : ReflTransGen b (f x) (f y) := by
  induction r with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (h _ _ hxy)

theorem reaches_root (t : Forest) (x : Vertex t) :
    ReflTransGen (Both (Arc t)) x (root t) := by
  induction t with
  | nil => cases x; exact .refl
  | cons s c d hc hd =>
    cases x with
    | inl x =>
      change ReflTransGen (Both (Arc (.cons s c d))) (Sum.inl x) (Sum.inr (root d))
      have a := reach_map (Y := Vertex (.cons s c d)) Sum.inl
        (b := Both (Arc (.cons s c d))) (fun _ _ h => h) (hc x)
      apply a.tail
      cases s
      · exact Or.inl ⟨rfl,rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl,rfl⟩
    | inr x =>
      exact reach_map (Y := Vertex (.cons s c d)) Sum.inr
        (b := Both (Arc (.cons s c d))) (fun _ _ h => h) (hd x)

structure JoinedIso {I J : Type*} {X : I → Type*} {Y : J → Type*}
    (sgn : I → Bool) (r : ∀ i, X i) (a : ∀ i, X i → X i → Prop)
    (sgn' : J → Bool) (r' : ∀ j, Y j) (a' : ∀ j, Y j → Y j → Prop) where
  e : Shape X ≃ Shape Y
  root_eq : e none = none
  arc_iff : ∀ x y, Joined sgn r a x y ↔ Joined sgn' r' a' (e x) (e y)

def JoinedIso.symm {I J : Type*} {X : I → Type*} {Y : J → Type*}
    {sgn : I → Bool} {r : ∀ i, X i} {a : ∀ i, X i → X i → Prop}
    {sgn' : J → Bool} {r' : ∀ j, Y j} {a' : ∀ j, Y j → Y j → Prop}
    (f : JoinedIso sgn r a sgn' r' a') : JoinedIso sgn' r' a' sgn r a :=
  ⟨f.e.symm, f.e.injective (by rw [Equiv.apply_symm_apply, f.root_eq]),
    fun x y => by simpa using (f.arc_iff (f.e.symm x) (f.e.symm y)).symm⟩

private theorem mapSome_exists {A B : Type*} (e : Option A ≃ Option B)
    (hr : e none = none) (x : A) : (e (some x)).isSome := by
  apply Option.isSome_iff_ne_none.mpr
  intro h
  have z := e.injective (h.trans hr.symm)
  cases z

def mapSome {A B : Type*} (e : Option A ≃ Option B) (hr : e none = none) (x : A) : B :=
  (e (some x)).get (mapSome_exists e hr x)

@[simp] theorem mapSome_spec {A B : Type*} (e : Option A ≃ Option B)
    (hr : e none = none) (x : A) : some (mapSome e hr x) = e (some x) :=
  Option.some_get _

def someEquiv {A B : Type*} (e : Option A ≃ Option B)
    (hr : e none = none) (hs : e.symm none = none) : A ≃ B where
  toFun := mapSome e hr
  invFun := mapSome e.symm hs
  left_inv x := Option.some.inj (by simp)
  right_inv x := Option.some.inj (by simp)

section Fibers
variable {I J : Type*} {X : I → Type*} {Y : J → Type*}
variable {sgn : I → Bool} {r : ∀ i, X i} {a : ∀ i, X i → X i → Prop}
variable {sgn' : J → Bool} {r' : ∀ j, Y j} {a' : ∀ j, Y j → Y j → Prop}
variable (f : JoinedIso sgn r a sgn' r' a')

abbrev outsideIso : (Σ i, X i) ≃ (Σ j, Y j) := someEquiv f.e f.root_eq f.symm.root_eq

abbrev slot (i : I) : J := (outsideIso f ⟨i,r i⟩).1

theorem same_slot_step {i : I} {x y : X i} (h : Both (a i) x y) :
    (outsideIso f ⟨i,x⟩).1 = (outsideIso f ⟨i,y⟩).1 := by
  rcases h with h | h
  · have h' := (f.arc_iff (some ⟨i,x⟩) (some ⟨i,y⟩)).mp (show Joined sgn r a _ _ from ⟨rfl,h⟩)
    rw [← mapSome_spec f.e f.root_eq ⟨i,x⟩, ← mapSome_spec f.e f.root_eq ⟨i,y⟩] at h'
    exact h'.choose
  · have h' := (f.arc_iff (some ⟨i,y⟩) (some ⟨i,x⟩)).mp (show Joined sgn r a _ _ from ⟨rfl,h⟩)
    rw [← mapSome_spec f.e f.root_eq ⟨i,y⟩, ← mapSome_spec f.e f.root_eq ⟨i,x⟩] at h'
    exact h'.choose.symm

theorem same_slot (path : ∀ i (x : X i), ReflTransGen (Both (a i)) x (r i))
    (i : I) (x : X i) : (outsideIso f ⟨i,x⟩).1 = slot f i := by
  have step : ∀ {u v : X i}, ReflTransGen (Both (a i)) u v →
      (outsideIso f ⟨i,u⟩).1 = (outsideIso f ⟨i,v⟩).1 := by
    intro u v hu
    induction hu with
    | refl => rfl
    | tail _ hr ih => exact ih.trans (same_slot_step f hr)
  exact step (path i x)

theorem preserves_child_root (i : I) :
    (outsideIso f ⟨i,r i⟩).2 = r' (slot f i) ∧ sgn' (slot f i) = sgn i := by
  cases hs : sgn i
  · have hf : Joined sgn r a (some ⟨i,r i⟩) none := ⟨hs,rfl⟩
    have H := (f.arc_iff (some ⟨i,r i⟩) none).mp hf
    rw [f.root_eq, ← mapSome_spec f.e f.root_eq ⟨i,r i⟩] at H
    exact ⟨H.2,H.1⟩
  · have hf : Joined sgn r a none (some ⟨i,r i⟩) := ⟨hs,rfl⟩
    have H := (f.arc_iff none (some ⟨i,r i⟩)).mp hf
    rw [f.root_eq, ← mapSome_spec f.e f.root_eq ⟨i,r i⟩] at H
    exact ⟨H.2,H.1⟩

theorem mapped_port (i : I) :
    outsideIso f ⟨i,r i⟩ = ⟨slot f i, r' (slot f i)⟩ := by
  have hr := (preserves_child_root f i).1
  exact Sigma.ext rfl (heq_of_eq hr)

theorem slot_left_inv (i : I) : slot f.symm (slot f i) = i := by
  have h := congrArg (outsideIso f).symm (mapped_port f i)
  rw [Equiv.symm_apply_apply] at h
  exact (congrArg Sigma.fst h).symm

theorem slot_right_inv (j : J) : slot f (slot f.symm j) = j := slot_left_inv f.symm j

def slotsEquiv : I ≃ J := ⟨slot f, slot f.symm, slot_left_inv f, slot_right_inv f⟩

def fiberTag {I : Type*} (X : I → Type*) (i : I) :
    X i ≃ { u : (Σ i, X i) // u.1 = i } where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun u := u.2 ▸ u.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,hj⟩
    change j = i at hj
    subst j
    rfl

variable (path : ∀ i (x : X i), ReflTransGen (Both (a i)) x (r i))

include path in
theorem fiber_iff (i : I) (u : Σ i, X i) :
    u.1 = i ↔ (outsideIso f u).1 = slot f i := by
  obtain ⟨j,x⟩ := u
  change j = i ↔ _
  rw [same_slot f path j x]
  exact ((slotsEquiv f).injective.eq_iff (a := j) (b := i)).symm

def fiberEquiv (i : I) : X i ≃ Y (slot f i) :=
  (fiberTag X i).trans
    (((outsideIso f).subtypeEquiv (fiber_iff f path i)).trans (fiberTag Y (slot f i)).symm)

theorem fiberEquiv_image (i : I) (x : X i) :
    outsideIso f ⟨i,x⟩ = ⟨slot f i, fiberEquiv f path i x⟩ := by
  let tag : {u : (Σ j, Y j) // u.1 = slot f i} :=
    (outsideIso f).subtypeEquiv (fiber_iff f path i) (fiberTag X i x)
  exact (congrArg Subtype.val ((fiberTag Y (slot f i)).apply_symm_apply tag)).symm

theorem fiberEquiv_root (i : I) : fiberEquiv f path i (r i) = r' (slot f i) := by
  have h := (fiberEquiv_image f path i (r i)).symm.trans (mapped_port f i)
  exact eq_of_heq (Sigma.mk.inj h).2

theorem fiberEquiv_arcs (i : I) (x y : X i) :
    a i x y ↔ a' (slot f i) (fiberEquiv f path i x) (fiberEquiv f path i y) := by
  have h := f.arc_iff (some ⟨i,x⟩) (some ⟨i,y⟩)
  rw [← mapSome_spec f.e f.root_eq ⟨i,x⟩, ← mapSome_spec f.e f.root_eq ⟨i,y⟩] at h
  change Joined sgn r a _ _ ↔
    Joined sgn' r' a' (some (outsideIso f ⟨i,x⟩)) (some (outsideIso f ⟨i,y⟩)) at h
  rw [fiberEquiv_image f path i x, fiberEquiv_image f path i y] at h
  simpa [Joined] using h

#print axioms fiberEquiv_arcs
#print axioms fiberEquiv_root

end Fibers

def joinedGraftIso {m n : Nat} (b : Fin m → Child) (c : Fin n → Child)
    (R : RootIso (graft m b) (graft n c)) :
    JoinedIso (fun i => (b i).1) (fun i => root (b i).2) (fun i => Arc (b i).2)
      (fun i => (c i).1) (fun i => root (c i).2) (fun i => Arc (c i).2) where
  e := (shapeEquiv m b).trans (R.vertices.trans (shapeEquiv n c).symm)
  root_eq := by
    change (shapeEquiv n c).symm (R.vertices (shapeEquiv m b none)) = none
    rw [shapeEquiv_root, R.at_root, ← shapeEquiv_root n c, Equiv.symm_apply_apply]
  arc_iff := by
    intro x y
    refine (shapeEquiv_arc m b x y).symm.trans ((R.arc_iff _ _).trans ?_)
    have h := shapeEquiv_arc n c ((shapeEquiv n c).symm (R.vertices (shapeEquiv m b x)))
      ((shapeEquiv n c).symm (R.vertices (shapeEquiv m b y)))
    simpa only [Equiv.apply_symm_apply] using h

theorem graft_get_eq_list (l : List Child) : graft l.length l.get = graftList l := by
  induction l with
  | nil => rfl
  | cons a l h =>
    obtain ⟨s,t⟩ := a
    change Forest.cons s t (graft l.length l.get) = Forest.cons s t (graftList l)
    rw [h]

theorem reaches_smaller_child (t : Forest) (c : Child) (h : c ∈ branches t) :
    links c.2 < links t := by
  induction t with
  | nil => simp [branches] at h
  | cons s a b ha hb =>
    simp only [branches, List.mem_cons] at h
    rcases h with rfl | h
    · simp [links]
      omega
    · have hh := hb h
      simp [links]
      omega

theorem ofFn_indexed_perm {m n : Nat} {A : Type*} (f : Fin m → A) (g : Fin n → A)
    (e : Fin m ≃ Fin n) (h : ∀ i, f i = g (e i)) :
    (List.ofFn f).Perm (List.ofFn g) := by
  have sz : m = n := by simpa using Fintype.card_congr e
  subst n
  have hh : f = g ∘ e := funext h
  rw [hh]
  exact Equiv.Perm.ofFn_comp_perm e g

theorem isomorphism_normalized_eq {t u : Forest} (R : RootIso t u) :
    normalize t = normalize u := by
  have step (k : Nat) : ∀ t u : Forest, links t = k → RootIso t u → normalize t = normalize u := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t u hsz R
      let bt := (branches t).get
      let bu := (branches u).get
      have et : graft (branches t).length bt = t := (graft_get_eq_list _).trans (graftList_branches _)
      have eu : graft (branches u).length bu = u := (graft_get_eq_list _).trans (graftList_branches _)
      let R' : RootIso (graft (branches t).length bt) (graft (branches u).length bu) :=
        et.symm ▸ eu.symm ▸ R
      let f := joinedGraftIso bt bu R'
      let e := slotsEquiv f
      have H : ∀ i, normChild (bt i) = normChild (bu (e i)) := by
        intro i
        have sign := (preserves_child_root f i).2.symm
        have path (i) (x : Vertex (bt i).2) := reaches_root (bt i).2 x
        let r : RootIso (bt i).2 (bu (e i)).2 :=
          ⟨fiberEquiv f path i, fiberEquiv_root f path i, fiberEquiv_arcs f path i⟩
        have smaller : links (bt i).2 < k := (reaches_smaller_child t (bt i)
          (by exact List.get_mem _ _)).trans_eq hsz
        exact Prod.ext sign (ih _ smaller _ _ rfl r)
      have p : (List.ofFn (fun i => normChild (bt i))).Perm
          (List.ofFn (fun j => normChild (bu j))) := ofFn_indexed_perm _ _ e H
      have pp : ((branches t).map normChild).Perm ((branches u).map normChild) := by
        simpa only [bt, bu, List.ofFn_comp', List.ofFn_get] using p
      have he := sortChildren_of_perm pp
      rw [← normalize_branches, ← normalize_branches] at he
      simpa only [graftList_branches] using congrArg graftList he
  exact step _ t u rfl R

/-- Both directions against arbitrary root- and arc-reflecting isomorphisms
of the semantic grammar vertices, not only sibling-swap certificates. -/
theorem normalized_key_iff_rooted_directed_iso {t u : Forest} :
    pack (word (normalize t)) = pack (word (normalize u)) ↔ Nonempty (RootIso t u) := by
  constructor
  · exact normalize_key_iso
  · rintro ⟨R⟩
    rw [isomorphism_normalized_eq R]

#print axioms isomorphism_normalized_eq
#print axioms normalized_key_iff_rooted_directed_iso
#print axioms reaches_root
#print axioms same_slot
#print axioms slotsEquiv
end SumnerSignedRoster
