import RootedEnumerator
import UnrootedKey
import Mathlib.Data.Finite.Sum
import Lean.Elab.Tactic.Omega

open scoped Sym2
namespace SumnerSignedRoster
open SimpleGraph SumnerUnrooted

theorem arc_asymm (t : Forest) {x y : Vertex t} (h : Arc t x y) : ¬ Arc t y x := by
  induction t with
  | nil => exact h.elim
  | cons s c d hc hd =>
    cases x <;> cases y
    · exact hc h
    · exact fun z => by
        have hn : s = false := h.1
        have hp : s = true := z.1
        simp [hn] at hp
    · exact fun z => by
        have hn : s = true := h.1
        have hp : s = false := z.1
        simp [hn] at hp
    · exact hd h

def syntaxGraph (t : Forest) : SimpleGraph (Vertex t) where
  Adj := Both (Arc t)
  symm := fun _ _ h => h.symm
  loopless := by intro x h; exact h.elim (fun h => arc_asymm t h h) (fun h => arc_asymm t h h)

theorem syntax_connected (t : Forest) : (syntaxGraph t).Connected := by
  have hr : ∀ {a b : Vertex t}, Relation.ReflTransGen (Both (Arc t)) a b →
      (syntaxGraph t).Reachable a b := by
    intro a b p
    induction p with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans ((show (syntaxGraph t).Adj _ _ from h).reachable)
  letI : Nonempty (Vertex t) := ⟨root t⟩
  constructor
  intro x y
  exact (hr (reaches_root t x)).trans (hr (reaches_root t y)).symm

def edgeColor {X Y : Type*} : Sym2 (X ⊕ Y) → Sym2 X ⊕ (Sym2 Y ⊕ Unit) :=
  Sym2.lift ⟨fun x y => match x,y with
    | .inl a,.inl b => .inl s(a,b)
    | .inr a,.inr b => .inr (.inl s(a,b))
    | _,_ => .inr (.inr ()),
    by intro x y; cases x <;> cases y <;> simp [Sym2.eq_swap]⟩

theorem color_left {X Y : Type*} (a : Sym2 X) :
    edgeColor (Sym2.map (Sum.inl : X → X ⊕ Y) a) = .inl a := by
  refine Sym2.inductionOn a ?_
  intro x y
  rfl

theorem color_right {X Y : Type*} (a : Sym2 Y) :
    edgeColor (Sym2.map (Sum.inr : Y → X ⊕ Y) a) = .inr (.inl a) := by
  refine Sym2.inductionOn a ?_
  intro x y
  rfl

private theorem cons_cross_edge (s : Bool) (c d : Forest) :
    s((Sum.inl (root c) : Vertex (.cons s c d)),Sum.inr (root d)) ∈ (syntaxGraph (.cons s c d)).edgeSet := by
  cases s
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl,rfl⟩

def edgeJoin (s : Bool) (c d : Forest) :
    (↑(syntaxGraph c).edgeSet ⊕ (↑(syntaxGraph d).edgeSet ⊕ Unit)) → ↑(syntaxGraph (.cons s c d)).edgeSet
  | .inl a => ⟨Sym2.map Sum.inl a.val, by
      rcases a with ⟨a,h⟩
      revert h
      refine Sym2.inductionOn a ?_
      intro x y h
      exact h⟩
  | .inr (.inl a) => ⟨Sym2.map Sum.inr a.val, by
      rcases a with ⟨a,h⟩
      revert h
      refine Sym2.inductionOn a ?_
      intro x y h
      exact h⟩
  | .inr (.inr _) => ⟨s(Sum.inl (root c),Sum.inr (root d)),cons_cross_edge s c d⟩

def edgeLabel {X Y : Type*} {P : Set (Sym2 X)} {Q : Set (Sym2 Y)} :
    (↑P ⊕ (↑Q ⊕ Unit)) → (Sym2 X ⊕ (Sym2 Y ⊕ Unit))
  | .inl x => .inl x.val
  | .inr (.inl y) => .inr (.inl y.val)
  | .inr (.inr u) => .inr (.inr u)

theorem edgeLabel_injective {X Y : Type*} {P : Set (Sym2 X)} {Q : Set (Sym2 Y)} :
    Function.Injective (edgeLabel (P:=P) (Q:=Q)) := by
  rintro (x | x | ⟨⟩) (y | y | ⟨⟩) h
  all_goals
    first
    | rfl
    | cases h
    | exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    | exact congrArg (fun a => Sum.inr (Sum.inl a)) (Subtype.ext (Sum.inl.inj (Sum.inr.inj h)))

theorem edgeJoin_color (s : Bool) (c d : Forest)
    (a : ↑(syntaxGraph c).edgeSet ⊕ (↑(syntaxGraph d).edgeSet ⊕ Unit)) :
    edgeColor (edgeJoin s c d a).val = edgeLabel a := by
  rcases a with a|a|⟨⟩
  · exact color_left a.val
  · exact color_right a.val
  · rfl

theorem edgeJoin_bijective (s : Bool) (c d : Forest) : Function.Bijective (edgeJoin s c d) := by
  constructor
  · intro a b h
    apply edgeLabel_injective
    rw [← edgeJoin_color s c d, ← edgeJoin_color s c d, h]
  · rintro ⟨a,h⟩
    revert h
    refine Sym2.inductionOn a ?_
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact ⟨.inl ⟨s(x,y),h⟩,rfl⟩
      | inr y =>
        change (s = false ∧ x = root c ∧ y = root d) ∨
          (s = true ∧ y = root d ∧ x = root c) at h
        have roots : x = root c ∧ y = root d :=
          h.elim (fun t => t.2) (fun t => t.2.symm)
        obtain ⟨rfl,rfl⟩ := roots
        exact ⟨.inr (.inr ()),rfl⟩
    | inr x =>
      cases y with
      | inl y =>
        change (s = true ∧ x = root d ∧ y = root c) ∨
          (s = false ∧ y = root c ∧ x = root d) at h
        have roots : x = root d ∧ y = root c :=
          h.elim (fun t => t.2) (fun t => t.2.symm)
        obtain ⟨rfl,rfl⟩ := roots
        exact ⟨.inr (.inr ()), Subtype.ext Sym2.eq_swap⟩
      | inr y => exact ⟨.inr (.inl ⟨s(x,y),h⟩),rfl⟩

theorem syntax_edge_card (t : Forest) : Nat.card ↑(syntaxGraph t).edgeSet = links t := by
  induction t with
  | nil =>
    have h : (syntaxGraph .nil).edgeSet = ∅ := by
      ext v
      refine Sym2.inductionOn v ?_
      intro x y
      change (False ∨ False) ↔ _
      simp
    rw [h]
    simp [links]
  | cons s c d hc hd =>
    have eq := Nat.card_congr (Equiv.ofBijective (edgeJoin s c d) (edgeJoin_bijective s c d))
    rw [Nat.card_sum, Nat.card_sum, hc, hd] at eq
    have hunit : Nat.card Unit = 1 := Nat.card_unique
    rw [hunit] at eq
    change _ = links c + links d + 1
    omega

theorem syntax_is_tree (t : Forest) : (syntaxGraph t).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨syntax_connected t,?_⟩
  rw [syntax_edge_card, vertex_card_eq_order]
  rfl

/-- Each generated syntax denotes an actual finite Mathlib oriented tree. -/
def syntaxOrientedTree (t : Forest) : OrientedTree (Vertex t) :=
  ⟨syntaxGraph t,syntax_is_tree t,Arc t,Or.inl,id,arc_asymm t⟩

#print axioms syntax_edge_card
#print axioms syntax_is_tree
#print axioms syntaxOrientedTree
end SumnerSignedRoster
