import HasseOrders
import HasseFiniteTarget

/-! Interpret the Boolean input without inheriting the numerical
order on its indices. Ranks and inversion-free words give the
same count, including the unique empty permutation. -/
namespace HasseCounting
open HasseVertexCoverFPT

structure Vertex (I : Input) where
  id : Fin I.n
  deriving DecidableEq

variable {I : Input}

def labels (I : Input) : Fin I.n ≃ Vertex I :=
  ⟨Vertex.mk,Vertex.id,fun _ => rfl,fun _ => rfl⟩

instance (I : Input) : Fintype (Vertex I) := Fintype.ofEquiv _ (labels I)

theorem vertex_card (I : Input) : Fintype.card (Vertex I) = I.n :=
  (Fintype.card_congr (labels I).symm).trans (Fintype.card_fin _)

instance (I : Input) : LT (Vertex I) := ⟨fun x y => I.ltTable x.id y.id = true⟩
instance (I : Input) : DecidableLT (Vertex I) :=
  fun x y => inferInstanceAs (Decidable (I.ltTable x.id y.id = true))

theorem asymm_table {x y : Vertex I} (h : x < y) (g : y < x) : False := by
  have a := I.trans h g
  rw [I.irrefl] at a
  contradiction

instance (I : Input) : PartialOrder (Vertex I) where
  le x y := x = y ∨ x < y
  lt := (· < ·)
  le_refl _ := .inl rfl
  le_trans := by
    rintro x y z (rfl|h) (rfl|g)
    · exact .inl rfl
    · exact .inr g
    · exact .inr h
    · exact .inr (I.trans h g)
  le_antisymm := by
    rintro x y (e|h) (d|g)
    · exact e
    · exact e
    · exact d.symm
    · exact (asymm_table h g).elim
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · intro h
      refine ⟨.inr h,?_⟩
      rintro (rfl|g)
      · exact asymm_table h h
      · exact asymm_table h g
    · rintro ⟨(rfl|h),g⟩
      · exact (g (.inl rfl)).elim
      · exact h

theorem edge_iff (x y : Vertex I) : x ⋖ y ↔ hasse I x.id y.id := by
  constructor
  · intro h
    exact ⟨h.1,fun ⟨i,a,b⟩ => h.2 (c := ⟨i⟩) a b⟩
  · rintro ⟨a,h⟩
    exact ⟨a,fun {z} b d => h ⟨z.id,b,d⟩⟩

def listing (e : Equiv.Perm (Fin I.n)) : List (Vertex I) :=
  List.ofFn (fun i => Vertex.mk (e.symm i))

theorem listing_full (e : Equiv.Perm (Fin I.n)) (x : Vertex I) : x ∈ listing e :=
  List.mem_ofFn.mpr ⟨e x.id,by simp⟩

theorem listing_nodup (e : Equiv.Perm (Fin I.n)) : (listing e).Nodup :=
  List.nodup_ofFn.mpr (fun _ _ h => e.symm.injective (congrArg Vertex.id h))

theorem listing_order (e : Equiv.Perm (Fin I.n)) :
    linearExtension I e ↔ (listing e).Pairwise (fun x y => ¬ y < x) := by
  rw [List.pairwise_iff_get]
  constructor
  · intro h i j hij g
    have b := h _ _ g
    have le : (listing e).length = I.n := List.length_ofFn
    have val (k : Fin (listing e).length) : e ((listing e).get k).id = Fin.cast le k := by
      obtain ⟨k,hk⟩ := k
      simp only [listing,List.get_eq_getElem,List.getElem_ofFn,Equiv.apply_symm_apply]
      rfl
    rw [val,val] at b
    exact Nat.not_lt_of_ge (Nat.le_of_lt hij) b
  · intro h i j g
    rcases lt_trichotomy (e i) (e j) with a|a|a
    · exact a
    · have := e.injective a
      subst j
      rw [I.irrefl] at g
      contradiction
    · have len : (listing e).length = I.n := List.length_ofFn
      apply False.elim
      apply h ⟨_,(e j).isLt.trans_eq len.symm⟩ ⟨_,(e i).isLt.trans_eq len.symm⟩ a
      simp only [listing,List.get_eq_getElem,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]
      exact g

def toWord (e : {e // linearExtension I e}) : Extensions (Vertex I) :=
  ⟨listing e.val,listing_nodup _,listing_full _,(listing_order _).mp e.property⟩

theorem word_bijective (I : Input) : Function.Bijective (toWord (I := I)) := by
  constructor
  · intro a b h
    have e : listing a.val = listing b.val := congrArg Subtype.val h
    have w := List.ofFn_injective e
    apply Subtype.ext
    exact Equiv.symm_bijective.injective (Equiv.ext fun i => congrArg Vertex.id (congrFun w i))
  · intro l
    let f := List.Nodup.getEquivOfForallMemList l.val l.property.1 l.property.2.1
    have len : l.val.length = I.n := by
      simpa [vertex_card] using Fintype.card_congr f
    let a := (finCongr len.symm).trans (f.trans (labels I).symm)
    have e : listing a.symm = l.val := by
      apply List.ext_get
      · exact List.length_ofFn.trans len.symm
      · intro j hj hk
        simp only [listing,List.get_eq_getElem,List.getElem_ofFn,Equiv.symm_symm]
        rfl
    exact ⟨⟨a.symm,(listing_order _).mpr (e.symm ▸ l.property.2.2)⟩,Subtype.ext e⟩

theorem count_words (I : Input) : count I = Nat.card (Extensions (Vertex I)) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ (word_bijective I)),
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

end HasseCounting
