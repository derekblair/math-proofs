import MathProofs.HasseTreedepth.Extensions
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# The compressed gadget poset

For oriented edges `left right : E → V`, a number of colors `r`, a modulus `p` and a class size
`s`, the poset `P'` lives on `Elem V E r p s`.

* anchors `a₀ < a₁ < ⋯ < a_{r+3}`;
* between `aⱼ` and `aⱼ₊₁` (`j < r + 2`) a *stick*: an antichain of `p - 1` elements;
* for each color `i < r`, between `aᵢ` and `aᵢ₊₁`, a *stalk*: `p - s - 1` leaves below a top;
* for each vertex `v`, between `a_r` and `a_{r+1}`, a stalk of `p - 2` leaves below a top;
* for each edge `e`, between `a_{r+1}` and `a_{r+2}`, a stalk of `p - 2` leaves below a top;
* petals `lower v i` (above the color-`i` top), `upper v i` (above `lower v i` and the
  top of `v`), and `pair e i j` (above the top of `e`, `upper (left e) i`, `upper (right e) j`,
  and also above `a_{r+2}` when `i = j`); all petals lie below `a_{r+3}`.

`Gen` lists the generating relations; they match the 25 constructors of the `Arc` relation of
the research note. The order is the transitive closure `prec`. The main result of this file,
`prec_iff`, describes `prec` explicitly: `x < y` iff `up x ≤ down y` or the pair is one of the
local relations `Loc`.
-/

universe u v

namespace HasseTreedepth

/-- The elements of the compressed poset. -/
inductive Elem (V : Type u) (E : Type v) (r p s : ℕ) where
  | anchor (i : Fin (r + 4))
  | stick (j : Fin (r + 2)) (a : Fin (p - 1))
  | colorLeaf (i : Fin r) (a : Fin (p - s - 1))
  | colorTop (i : Fin r)
  | vertexLeaf (v : V) (a : Fin (p - 2))
  | vertexTop (v : V)
  | edgeLeaf (e : E) (a : Fin (p - 2))
  | edgeTop (e : E)
  | lower (v : V) (i : Fin r)
  | upper (v : V) (i : Fin r)
  | pair (e : E) (i j : Fin r)
  deriving DecidableEq

namespace Elem

variable {V : Type u} {E : Type v} {r p s : ℕ}

/-- A sum-of-products model of `Elem`, used to count it. -/
abbrev Model (V : Type u) (E : Type v) (r p s : ℕ) :=
  Fin (r + 4) ⊕ (Fin (r + 2) × Fin (p - 1)) ⊕ (Fin r × Fin (p - s - 1)) ⊕ Fin r ⊕
    (V × Fin (p - 2)) ⊕ V ⊕ (E × Fin (p - 2)) ⊕ E ⊕ (V × Fin r) ⊕ (V × Fin r) ⊕
    (E × Fin r × Fin r)

/-- Translation to the model. -/
def toModel : Elem V E r p s → Model V E r p s
  | anchor i => .inl i
  | stick j a => .inr (.inl (j, a))
  | colorLeaf i a => .inr (.inr (.inl (i, a)))
  | colorTop i => .inr (.inr (.inr (.inl i)))
  | vertexLeaf w a => .inr (.inr (.inr (.inr (.inl (w, a)))))
  | vertexTop w => .inr (.inr (.inr (.inr (.inr (.inl w)))))
  | edgeLeaf e a => .inr (.inr (.inr (.inr (.inr (.inr (.inl (e, a)))))))
  | edgeTop e => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl e)))))))
  | lower w i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (w, i)))))))))
  | upper w i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (w, i))))))))))
  | pair e i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (e, i, j))))))))))

/-- Translation from the model. -/
def ofModel : Model V E r p s → Elem V E r p s
  | .inl i => anchor i
  | .inr (.inl (j, a)) => stick j a
  | .inr (.inr (.inl (i, a))) => colorLeaf i a
  | .inr (.inr (.inr (.inl i))) => colorTop i
  | .inr (.inr (.inr (.inr (.inl (w, a))))) => vertexLeaf w a
  | .inr (.inr (.inr (.inr (.inr (.inl w))))) => vertexTop w
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (e, a))))))) => edgeLeaf e a
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))) => edgeTop e
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (w, i))))))))) => lower w i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (w, i)))))))))) => upper w i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (e, i, j)))))))))) => pair e i j

/-- `Elem` is equivalent to its model. -/
def equivModel : Elem V E r p s ≃ Model V E r p s where
  toFun := toModel
  invFun := ofModel
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with i | ⟨j, a⟩ | ⟨i, a⟩ | i | ⟨w, a⟩ | w | ⟨e, a⟩ | e | ⟨w, i⟩ | ⟨w, i⟩ |
      ⟨e, i, j⟩ <;> rfl

instance [Fintype V] [Fintype E] : Fintype (Elem V E r p s) :=
  Fintype.ofEquiv _ equivModel.symm

/-- The exact number of elements. -/
theorem card_eq [Fintype V] [Fintype E] :
    Fintype.card (Elem V E r p s) =
      (r + 4) + (r + 2) * (p - 1) + r * (p - s - 1) + r + Fintype.card V * (p - 2) +
        Fintype.card V + Fintype.card E * (p - 2) + Fintype.card E + Fintype.card V * r +
        Fintype.card V * r + Fintype.card E * (r * r) := by
  rw [Fintype.card_congr equivModel]
  simp only [Model, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Petals are the elements `lower`, `upper` and `pair`. -/
def petal : Elem V E r p s → Bool
  | lower _ _ => true
  | upper _ _ => true
  | pair _ _ _ => true
  | _ => false

/-- Anchors. -/
def isAnchor : Elem V E r p s → Bool
  | anchor _ => true
  | _ => false

theorem eq_anchor_of_isAnchor {x : Elem V E r p s} (h : x.isAnchor = true) :
    ∃ i, x = anchor i := by
  cases x <;> simp_all [isAnchor]

end Elem

open Elem

section Order

variable {V : Type u} {E : Type v} {r p s : ℕ} (left right : E → V)

/-- The generating relations; they are the `Arc` constructors of the research note. -/
inductive Gen : Elem V E r p s → Elem V E r p s → Prop
  | anchorNext (i : Fin (r + 3)) : Gen (anchor i.castSucc) (anchor i.succ)
  | stickIn (j : Fin (r + 2)) (a : Fin (p - 1)) :
      Gen (anchor (j.castLE (by omega))) (stick j a)
  | stickOut (j : Fin (r + 2)) (a : Fin (p - 1)) :
      Gen (stick j a) (anchor (j.succ.castLE (by omega)))
  | colorIn (i : Fin r) (a : Fin (p - s - 1)) : Gen (anchor (i.castLE (by omega))) (colorLeaf i a)
  | colorEmptyIn (i : Fin r) (h : p - s - 1 = 0) : Gen (anchor (i.castLE (by omega))) (colorTop i)
  | colorOwn (i : Fin r) (a : Fin (p - s - 1)) : Gen (colorLeaf i a) (colorTop i)
  | colorOut (i : Fin r) : Gen (colorTop i) (anchor (i.succ.castLE (by omega)))
  | vertexIn (w : V) (a : Fin (p - 2)) : Gen (anchor ⟨r, by omega⟩) (vertexLeaf w a)
  | vertexEmptyIn (w : V) (h : p - 2 = 0) : Gen (anchor ⟨r, by omega⟩) (vertexTop w)
  | vertexOwn (w : V) (a : Fin (p - 2)) : Gen (vertexLeaf w a) (vertexTop w)
  | vertexOut (w : V) : Gen (vertexTop w) (anchor ⟨r + 1, by omega⟩)
  | edgeIn (e : E) (a : Fin (p - 2)) : Gen (anchor ⟨r + 1, by omega⟩) (edgeLeaf e a)
  | edgeEmptyIn (e : E) (h : p - 2 = 0) : Gen (anchor ⟨r + 1, by omega⟩) (edgeTop e)
  | edgeOwn (e : E) (a : Fin (p - 2)) : Gen (edgeLeaf e a) (edgeTop e)
  | edgeOut (e : E) : Gen (edgeTop e) (anchor ⟨r + 2, by omega⟩)
  | colorLower (w : V) (i : Fin r) : Gen (colorTop i) (lower w i)
  | lowerUpper (w : V) (i : Fin r) : Gen (lower w i) (upper w i)
  | vertexUpper (w : V) (i : Fin r) : Gen (vertexTop w) (upper w i)
  | lowerBound (w : V) (i : Fin r) : Gen (lower w i) (anchor ⟨r + 3, by omega⟩)
  | upperBound (w : V) (i : Fin r) : Gen (upper w i) (anchor ⟨r + 3, by omega⟩)
  | edgePair (e : E) (i j : Fin r) : Gen (edgeTop e) (pair e i j)
  | leftPair (e : E) (i j : Fin r) : Gen (upper (left e) i) (pair e i j)
  | rightPair (e : E) (i j : Fin r) : Gen (upper (right e) j) (pair e i j)
  | pairBound (e : E) (i j : Fin r) : Gen (pair e i j) (anchor ⟨r + 3, by omega⟩)
  | sameColorGuard (e : E) (i : Fin r) : Gen (anchor ⟨r + 2, by omega⟩) (pair e i i)

/-- The strict order of the poset: the transitive closure of the generators. -/
def prec : Elem V E r p s → Elem V E r p s → Prop := Relation.TransGen (Gen left right)

/-- Twice the index of the highest anchor below, plus one (for anchors: twice the index). -/
def down : Elem V E r p s → ℕ
  | anchor i => 2 * i
  | stick j _ => 2 * j + 1
  | colorLeaf i _ => 2 * i + 1
  | colorTop i => 2 * i + 1
  | vertexLeaf _ _ => 2 * r + 1
  | vertexTop _ => 2 * r + 1
  | edgeLeaf _ _ => 2 * r + 3
  | edgeTop _ => 2 * r + 3
  | lower _ i => 2 * i + 1
  | upper _ _ => 2 * r + 1
  | pair _ i j => if i = j then 2 * r + 5 else 2 * r + 3

/-- Twice the index of the lowest anchor above (for anchors: twice the index, plus one). -/
def up : Elem V E r p s → ℕ
  | anchor i => 2 * i + 1
  | stick j _ => 2 * j + 2
  | colorLeaf i _ => 2 * i + 2
  | colorTop i => 2 * i + 2
  | vertexLeaf _ _ => 2 * r + 2
  | vertexTop _ => 2 * r + 2
  | edgeLeaf _ _ => 2 * r + 4
  | edgeTop _ => 2 * r + 4
  | lower _ _ => 2 * r + 6
  | upper _ _ => 2 * r + 6
  | pair _ _ _ => 2 * r + 6

/-- The relations inside one gadget that do not pass through an anchor. -/
def Loc : Elem V E r p s → Elem V E r p s → Prop
  | colorLeaf i _, colorTop i' => i = i'
  | colorLeaf i _, lower _ i' => i = i'
  | colorTop i, lower _ i' => i = i'
  | lower w i, upper w' i' => w = w' ∧ i = i'
  | lower w i, pair e k l => (left e = w ∧ k = i) ∨ (right e = w ∧ l = i)
  | upper w i, pair e k l => (left e = w ∧ k = i) ∨ (right e = w ∧ l = i)
  | vertexLeaf w _, vertexTop w' => w = w'
  | vertexLeaf w _, upper w' _ => w = w'
  | vertexTop w, upper w' _ => w = w'
  | edgeLeaf e _, edgeTop e' => e = e'
  | edgeLeaf e _, pair e' _ _ => e = e'
  | edgeTop e, pair e' _ _ => e = e'
  | _, _ => False

/-- The explicit form of the order. -/
def Rel (x y : Elem V E r p s) : Prop := up x ≤ down y ∨ Loc left right x y

variable {left right}

theorem down_lt_up (x : Elem V E r p s) : down x < up x := by
  cases x <;> simp only [down, up] <;> (try split_ifs) <;> omega

theorem down_le_of_loc {x y : Elem V E r p s} (h : Loc left right x y) : down x ≤ down y := by
  cases x <;> cases y <;> simp only [Loc] at h <;> simp only [down] <;> (try split_ifs) <;>
    (try subst_vars) <;> omega

theorem up_le_of_loc {x y : Elem V E r p s} (h : Loc left right x y) : up x ≤ up y := by
  cases x <;> cases y <;> simp only [Loc] at h <;> simp only [up] <;> (try subst_vars) <;> omega

theorem not_loc_anchor_left (i : Fin (r + 4)) (y : Elem V E r p s) :
    ¬ Loc left right (anchor i) y := by
  cases y <;> simp [Loc]

theorem not_loc_anchor_right (x : Elem V E r p s) (i : Fin (r + 4)) :
    ¬ Loc left right x (anchor i) := by
  cases x <;> simp [Loc]

theorem petal_of_loc {x y : Elem V E r p s} (h : Loc left right x y) (hx : x.petal = true) :
    y.petal = true := by
  cases x <;> cases y <;> simp_all [Loc, Elem.petal]

theorem loc_trans {x y z : Elem V E r p s} (h1 : Loc left right x y) (h2 : Loc left right y z) :
    Rel left right x z := by
  unfold Rel
  cases x <;> cases y <;> simp only [Loc] at h1 <;> cases z <;> simp only [Loc] at h2 <;>
    simp only [up, down, Loc] <;> (try split_ifs) <;>
    first
    | (left; omega)
    | (right; subst_vars; trivial)
    | (right; obtain ⟨rfl, rfl⟩ := h1; exact h2)

theorem not_loc_self (x : Elem V E r p s) : ¬ Loc left right x x := by
  cases x <;> simp [Loc]

theorem rel_trans {x y z : Elem V E r p s} (h1 : Rel left right x y) (h2 : Rel left right y z) :
    Rel left right x z := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (by have := down_lt_up y; omega)
  · exact Or.inl (h1.trans (down_le_of_loc h2))
  · exact Or.inl ((up_le_of_loc h1).trans h2)
  · exact loc_trans h1 h2

theorem rel_irrefl (x : Elem V E r p s) : ¬ Rel left right x x := by
  rintro (h | h)
  · exact absurd h (Nat.not_le.2 (down_lt_up x))
  · exact not_loc_self x h

theorem rel_of_gen {x y : Elem V E r p s} (h : Gen left right x y) : Rel left right x y := by
  unfold Rel
  cases h <;> simp only [up, down, Loc, Fin.val_castLE, Fin.val_castSucc, Fin.val_succ] <;>
    (try split_ifs) <;>
    first
    | (left; omega)
    | (right; simp)

theorem anchor_chain (i j : ℕ) (hi : i < r + 4) (hj : j < r + 4) (hij : i < j) :
    Relation.TransGen (Gen left right) (anchor ⟨i, hi⟩ : Elem V E r p s) (anchor ⟨j, hj⟩) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step : Gen left right (anchor ⟨j, by omega⟩ : Elem V E r p s) (anchor ⟨j + 1, hj⟩) :=
      Gen.anchorNext ⟨j, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · exact Relation.TransGen.tail (ih (by omega) h) step
    · exact Relation.TransGen.single step

theorem anchor_chain_le (i j : ℕ) (hi : i < r + 4) (hj : j < r + 4) (hij : i ≤ j) :
    Relation.ReflTransGen (Gen left right) (anchor ⟨i, hi⟩ : Elem V E r p s)
      (anchor ⟨j, hj⟩) := by
  rcases Nat.lt_or_eq_of_le hij with h | rfl
  · exact (anchor_chain i j hi hj h).to_reflTransGen
  · exact Relation.ReflTransGen.refl

/-- Every non-anchor lies below the anchor `up x / 2`. -/
theorem exists_anchor_above (x : Elem V E r p s) (hx : x.isAnchor = false) :
    ∃ k, ∃ hk : k < r + 4, 2 * k = up x ∧
      Relation.TransGen (Gen left right) x (anchor ⟨k, hk⟩) := by
  cases x with
  | anchor i => simp [Elem.isAnchor] at hx
  | stick j a => exact ⟨j + 1, by omega, rfl, .single (Gen.stickOut j a)⟩
  | colorLeaf i a =>
    exact ⟨i + 1, by omega, rfl,
      .head (Gen.colorOwn i a) (.single (Gen.colorOut i))⟩
  | colorTop i => exact ⟨i + 1, by omega, rfl, .single (Gen.colorOut i)⟩
  | vertexLeaf w a =>
    exact ⟨r + 1, by omega, rfl,
      .head (Gen.vertexOwn w a) (.single (Gen.vertexOut w))⟩
  | vertexTop w => exact ⟨r + 1, by omega, rfl, .single (Gen.vertexOut w)⟩
  | edgeLeaf e a =>
    exact ⟨r + 2, by omega, rfl,
      .head (Gen.edgeOwn e a) (.single (Gen.edgeOut e))⟩
  | edgeTop e => exact ⟨r + 2, by omega, rfl, .single (Gen.edgeOut e)⟩
  | lower w i => exact ⟨r + 3, by omega, rfl, .single (Gen.lowerBound w i)⟩
  | upper w i => exact ⟨r + 3, by omega, rfl, .single (Gen.upperBound w i)⟩
  | pair e i j => exact ⟨r + 3, by omega, rfl, .single (Gen.pairBound e i j)⟩

theorem colorTop_above (i : Fin r) :
    Relation.TransGen (Gen left right) (anchor ⟨i, by omega⟩ : Elem V E r p s) (colorTop i) := by
  by_cases h : p - s - 1 = 0
  · exact .single (Gen.colorEmptyIn i h)
  · exact .tail (.single (Gen.colorIn i ⟨0, by omega⟩)) (Gen.colorOwn i ⟨0, by omega⟩)

theorem vertexTop_above (w : V) :
    Relation.TransGen (Gen left right) (anchor ⟨r, by omega⟩ : Elem V E r p s) (vertexTop w) := by
  by_cases h : p - 2 = 0
  · exact .single (Gen.vertexEmptyIn w h)
  · exact .tail (.single (Gen.vertexIn w ⟨0, by omega⟩)) (Gen.vertexOwn w ⟨0, by omega⟩)

theorem edgeTop_above (e : E) :
    Relation.TransGen (Gen left right) (anchor ⟨r + 1, by omega⟩ : Elem V E r p s)
      (edgeTop e) := by
  by_cases h : p - 2 = 0
  · exact .single (Gen.edgeEmptyIn e h)
  · exact .tail (.single (Gen.edgeIn e ⟨0, by omega⟩)) (Gen.edgeOwn e ⟨0, by omega⟩)

theorem down_pair_same (e : E) (i : Fin r) : down (pair e i i : Elem V E r p s) = 2 * r + 5 := by
  simp [down]

theorem down_pair_ne {e : E} {i j : Fin r} (h : i ≠ j) :
    down (pair e i j : Elem V E r p s) = 2 * r + 3 := by
  simp [down, h]

/-- Every non-anchor lies above the anchor `(down x - 1) / 2`. -/
theorem exists_anchor_below (x : Elem V E r p s) (hx : x.isAnchor = false) :
    ∃ k, ∃ hk : k < r + 4, 2 * k + 1 = down x ∧
      Relation.TransGen (Gen left right) (anchor ⟨k, hk⟩) x := by
  cases x with
  | anchor i => simp [Elem.isAnchor] at hx
  | stick j a => exact ⟨j, by omega, rfl, .single (Gen.stickIn j a)⟩
  | colorLeaf i a => exact ⟨i, by omega, rfl, .single (Gen.colorIn i a)⟩
  | colorTop i => exact ⟨i, by omega, rfl, colorTop_above i⟩
  | vertexLeaf w a => exact ⟨r, by omega, rfl, .single (Gen.vertexIn w a)⟩
  | vertexTop w => exact ⟨r, by omega, rfl, vertexTop_above w⟩
  | edgeLeaf e a => exact ⟨r + 1, by omega, rfl, .single (Gen.edgeIn e a)⟩
  | edgeTop e => exact ⟨r + 1, by omega, rfl, edgeTop_above e⟩
  | lower w i => exact ⟨i, by omega, rfl, .tail (colorTop_above i) (Gen.colorLower w i)⟩
  | upper w i => exact ⟨r, by omega, rfl, .tail (vertexTop_above w) (Gen.vertexUpper w i)⟩
  | pair e i j =>
    by_cases hij : i = j
    · subst hij
      exact ⟨r + 2, by omega, by rw [down_pair_same]; omega, .single (Gen.sameColorGuard e i)⟩
    · exact ⟨r + 1, by omega, by rw [down_pair_ne hij]; omega,
        .tail (edgeTop_above e) (Gen.edgePair e i j)⟩

theorem down_anchor (i : Fin (r + 4)) : down (anchor i : Elem V E r p s) = 2 * i := rfl

theorem up_anchor (i : Fin (r + 4)) : up (anchor i : Elem V E r p s) = 2 * i + 1 := rfl

theorem transGen_of_loc {x y : Elem V E r p s} (h : Loc left right x y) :
    Relation.TransGen (Gen left right) x y := by
  cases x <;> cases y <;> simp only [Loc] at h <;> (try subst_vars)
  · exact .single (Gen.colorOwn _ _)
  · exact .tail (.single (Gen.colorOwn _ _)) (Gen.colorLower _ _)
  · exact .single (Gen.colorLower _ _)
  · exact .single (Gen.vertexOwn _ _)
  · exact .tail (.single (Gen.vertexOwn _ _)) (Gen.vertexUpper _ _)
  · exact .single (Gen.vertexUpper _ _)
  · exact .single (Gen.edgeOwn _ _)
  · exact .tail (.single (Gen.edgeOwn _ _)) (Gen.edgePair _ _ _)
  · exact .single (Gen.edgePair _ _ _)
  · obtain ⟨rfl, rfl⟩ := h
    exact .single (Gen.lowerUpper _ _)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .tail (.single (Gen.lowerUpper _ _)) (Gen.leftPair _ _ _)
    · exact .tail (.single (Gen.lowerUpper _ _)) (Gen.rightPair _ _ _)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .single (Gen.leftPair _ _ _)
    · exact .single (Gen.rightPair _ _ _)

theorem transGen_of_rel {x y : Elem V E r p s} (h : Rel left right x y) :
    Relation.TransGen (Gen left right) x y := by
  rcases h with h | h
  · cases hx : x.isAnchor <;> cases hy : y.isAnchor
    · obtain ⟨k, hk, hku, hxk⟩ := exists_anchor_above (left := left) (right := right) x hx
      obtain ⟨l, hl, hld, hly⟩ := exists_anchor_below (left := left) (right := right) y hy
      exact hxk.trans (Relation.TransGen.trans_right (anchor_chain_le k l hk hl (by omega)) hly)
    · obtain ⟨k, hk, hku, hxk⟩ := exists_anchor_above (left := left) (right := right) x hx
      obtain ⟨j, rfl⟩ := Elem.eq_anchor_of_isAnchor hy
      rw [down_anchor] at h
      exact hxk.trans_left (anchor_chain_le k j hk j.isLt (by omega))
    · obtain ⟨i, rfl⟩ := Elem.eq_anchor_of_isAnchor hx
      obtain ⟨l, hl, hld, hly⟩ := exists_anchor_below (left := left) (right := right) y hy
      rw [up_anchor] at h
      exact Relation.TransGen.trans_right (anchor_chain_le i l i.isLt hl (by omega)) hly
    · obtain ⟨i, rfl⟩ := Elem.eq_anchor_of_isAnchor hx
      obtain ⟨j, rfl⟩ := Elem.eq_anchor_of_isAnchor hy
      rw [up_anchor, down_anchor] at h
      exact anchor_chain i j i.isLt j.isLt (by omega)
  · exact transGen_of_loc h

/-- The order of the gadget poset, explicitly. -/
theorem prec_iff {x y : Elem V E r p s} : prec left right x y ↔ Rel left right x y := by
  constructor
  · intro h
    induction h with
    | single h => exact rel_of_gen h
    | tail _ h ih => exact rel_trans ih (rel_of_gen h)
  · exact transGen_of_rel

instance : IsStrictOrder (Elem V E r p s) (prec left right) where
  irrefl x h := rel_irrefl x (prec_iff.1 h)
  trans _ _ _ h1 h2 := Relation.TransGen.trans h1 h2

end Order

end HasseTreedepth
