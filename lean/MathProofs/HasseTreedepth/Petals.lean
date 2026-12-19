import MathProofs.HasseTreedepth.Pieces
import MathProofs.HasseTreedepth.Colorings
import Mathlib.Data.Fintype.BigOperators

/-!
# The petal poset

The petals `lower w i`, `upper w i`, `pair e i j` with their order form a poset that does not
depend on `p` or `s`. `Petal.toElem` embeds it in the gadget `Elem V E r p s`, preserving the
order (`prec_toElem`), so the extensions of the petals left over by a coloring are counted
once for all primes (`petalSum`).
-/

universe u v

namespace HasseTreedepth

open Finset

/-- The petals on their own. -/
inductive Petal (V : Type u) (E : Type v) (r : ℕ) where
  | lower (w : V) (i : Fin r)
  | upper (w : V) (i : Fin r)
  | pair (e : E) (i j : Fin r)
  deriving DecidableEq

namespace Petal

variable {V : Type u} {E : Type v} {r : ℕ}

/-- A sum type equivalent to `Petal V E r`. -/
abbrev Model (V : Type u) (E : Type v) (r : ℕ) :=
  (V × Fin r) ⊕ (V × Fin r) ⊕ (E × Fin r × Fin r)

/-- The petal as an element of `Model`. -/
def toModel : Petal V E r → Model V E r
  | lower w i => Sum.inl (w, i)
  | upper w i => Sum.inr (Sum.inl (w, i))
  | pair e i j => Sum.inr (Sum.inr (e, i, j))

/-- The petal of an element of `Model`. -/
def ofModel : Model V E r → Petal V E r
  | Sum.inl (w, i) => lower w i
  | Sum.inr (Sum.inl (w, i)) => upper w i
  | Sum.inr (Sum.inr (e, i, j)) => pair e i j

/-- `Petal V E r` is equivalent to `Model V E r`. -/
def equivModel : Petal V E r ≃ Model V E r where
  toFun := toModel
  invFun := ofModel
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨w, i⟩ | ⟨w, i⟩ | ⟨e, i, j⟩ <;> rfl

instance [Fintype V] [Fintype E] : Fintype (Petal V E r) := Fintype.ofEquiv _ equivModel.symm

theorem card_eq [Fintype V] [Fintype E] :
    Fintype.card (Petal V E r) =
      Fintype.card V * r + Fintype.card V * r + Fintype.card E * (r * r) := by
  rw [Fintype.card_congr equivModel]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The order on petals: the local relation of the gadget, restricted to petals. -/
def lt (left right : E → V) : Petal V E r → Petal V E r → Prop
  | lower w i, upper w' i' => w = w' ∧ i = i'
  | lower w i, pair e k l => (left e = w ∧ k = i) ∨ (right e = w ∧ l = i)
  | upper w i, pair e k l => (left e = w ∧ k = i) ∨ (right e = w ∧ l = i)
  | _, _ => False

instance (left right : E → V) : IsStrictOrder (Petal V E r) (lt left right) where
  irrefl a := by cases a <;> simp [lt]
  trans a b c h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp only [lt] at h1 h2 ⊢
    obtain ⟨rfl, rfl⟩ := h1
    exact h2

/-- The petal inside the gadget. -/
def toElem {p s : ℕ} : Petal V E r → Elem V E r p s
  | lower w i => Elem.lower w i
  | upper w i => Elem.upper w i
  | pair e i j => Elem.pair e i j

theorem toElem_injective {p s : ℕ} :
    Function.Injective (toElem : Petal V E r → Elem V E r p s) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toElem]

/-- `toElem` as an embedding. -/
def toElemEmb {p s : ℕ} : Petal V E r ↪ Elem V E r p s := ⟨toElem, toElem_injective⟩

theorem petal_toElem {p s : ℕ} (a : Petal V E r) : (toElem a : Elem V E r p s).petal = true := by
  cases a <;> rfl

/-- The embedding preserves and reflects the order. -/
theorem prec_toElem {p s : ℕ} {left right : E → V} (a b : Petal V E r) :
    prec left right (toElem a : Elem V E r p s) (toElem b) ↔ lt left right a b := by
  rw [prec_iff_loc]
  · cases a <;> cases b <;> exact Iff.rfl
  · rw [up_of_petal (petal_toElem a)]
    cases b <;> simp only [toElem, down] <;> (try split_ifs) <;> omega

/-- The petals placed by a coloring `k`: `lower w (k w)`, `upper w (k w)` and
`pair e (k (left e)) (k (right e))`. -/
def Placed (left right : E → V) (k : V → Fin r) : Petal V E r → Prop
  | lower w i => i = k w
  | upper w i => i = k w
  | pair e i j => i = k (left e) ∧ j = k (right e)

instance (left right : E → V) (k : V → Fin r) : DecidablePred (Placed left right k)
  | lower w i => inferInstanceAs (Decidable (i = k w))
  | upper w i => inferInstanceAs (Decidable (i = k w))
  | pair e i j => inferInstanceAs (Decidable (i = k (left e) ∧ j = k (right e)))

/-- The petals left over by a coloring. -/
def trash [Fintype V] [Fintype E] (left right : E → V) (k : V → Fin r) : Finset (Petal V E r) :=
  univ.filter (fun x => ¬ Placed left right k x)

end Petal

section Count

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {r : ℕ}

/-- The petal count: extensions of the leftover petals, summed over balanced proper
colorings. It does not depend on `p`. -/
noncomputable def petalSum (s : ℕ) (left right : E → V) : ℕ :=
  ∑ k ∈ univ.filter (fun k : V → Fin r => Balanced s k ∧ Proper left right k),
    extCount (Petal.lt left right) (Petal.trash left right k)

theorem petalSum_pos {s : ℕ} {left right : E → V}
    (h : ∃ k : V → Fin r, Balanced s k ∧ Proper left right k) :
    0 < petalSum (V := V) (E := E) (r := r) s left right := by
  obtain ⟨k, hk⟩ := h
  exact lt_of_lt_of_le (extCount_pos _)
    (Finset.single_le_sum (f := fun k => extCount (Petal.lt left right) (Petal.trash left right k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩))

theorem petalSum_eq_zero {s : ℕ} {left right : E → V}
    (h : ¬ ∃ k : V → Fin r, Balanced s k ∧ Proper left right k) :
    petalSum (V := V) (E := E) (r := r) s left right = 0 := by
  rw [petalSum, Finset.sum_eq_zero]
  intro k hk
  exact absurd ⟨k, (Finset.mem_filter.1 hk).2⟩ h

theorem petalSum_le (s : ℕ) (left right : E → V) :
    petalSum (V := V) (E := E) (r := r) s left right ≤
      r ^ Fintype.card V * (Fintype.card (Petal V E r)).factorial := by
  calc petalSum (V := V) (E := E) (r := r) s left right
      ≤ ∑ _k ∈ univ.filter (fun k : V → Fin r => Balanced s k ∧ Proper left right k),
          (Fintype.card (Petal V E r)).factorial :=
        Finset.sum_le_sum fun k _ =>
          (extCount_le_factorial _).trans (Nat.factorial_le (Finset.card_le_univ _))
    _ ≤ ∑ _k : V → Fin r, (Fintype.card (Petal V E r)).factorial :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = r ^ Fintype.card V * (Fintype.card (Petal V E r)).factorial := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]

end Count

section Embed

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {r p s : ℕ} {left right : E → V}

theorem lower_mem_placed {k : V → Fin r} {w : V} {i : Fin r} :
    (Elem.lower w i : Elem V E r p s) ∈ lowerSetK k ∪ upperSet k ∪ pairSet left right k ↔
      i = k w := by
  simp only [Finset.mem_union, mem_lowerSetK, mem_upperSet, mem_pairSet]
  constructor
  · rintro ((⟨w', h⟩ | ⟨w', h⟩) | ⟨e, h⟩)
    · obtain ⟨rfl, rfl⟩ := Elem.lower.inj h
      rfl
    · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro rfl
    exact Or.inl (Or.inl ⟨w, rfl⟩)

theorem upper_mem_placed {k : V → Fin r} {w : V} {i : Fin r} :
    (Elem.upper w i : Elem V E r p s) ∈ lowerSetK k ∪ upperSet k ∪ pairSet left right k ↔
      i = k w := by
  simp only [Finset.mem_union, mem_lowerSetK, mem_upperSet, mem_pairSet]
  constructor
  · rintro ((⟨w', h⟩ | ⟨w', h⟩) | ⟨e, h⟩)
    · exact absurd h (by simp)
    · obtain ⟨rfl, rfl⟩ := Elem.upper.inj h
      rfl
    · exact absurd h (by simp)
  · rintro rfl
    exact Or.inl (Or.inr ⟨w, rfl⟩)

theorem pair_mem_placed {k : V → Fin r} {e : E} {i j : Fin r} :
    (Elem.pair e i j : Elem V E r p s) ∈ lowerSetK k ∪ upperSet k ∪ pairSet left right k ↔
      i = k (left e) ∧ j = k (right e) := by
  simp only [Finset.mem_union, mem_lowerSetK, mem_upperSet, mem_pairSet]
  constructor
  · rintro ((⟨w', h⟩ | ⟨w', h⟩) | ⟨e', h⟩)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · obtain ⟨rfl, rfl, rfl⟩ := Elem.pair.inj h
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Or.inr ⟨e, rfl⟩

/-- The leftover petals inside the gadget. -/
theorem map_trash (k : V → Fin r) :
    (Petal.trash left right k).map (Petal.toElemEmb (p := p) (s := s)) =
      univ.filter (fun x : Elem V E r p s =>
        x.petal = true ∧ x ∉ lowerSetK k ∪ upperSet k ∪ pairSet left right k) := by
  ext x
  rw [Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Finset.mem_univ _, Petal.petal_toElem a, ?_⟩
    have ha' := (Finset.mem_filter.1 ha).2
    cases a with
    | lower w i => exact fun h => ha' (lower_mem_placed.1 h)
    | upper w i => exact fun h => ha' (upper_mem_placed.1 h)
    | pair e i j => exact fun h => ha' (pair_mem_placed.1 h)
  · rintro ⟨-, hx, hxn⟩
    cases x with
    | lower w i =>
      exact ⟨Petal.lower w i,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hxn (lower_mem_placed.2 h)⟩, rfl⟩
    | upper w i =>
      exact ⟨Petal.upper w i,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hxn (upper_mem_placed.2 h)⟩, rfl⟩
    | pair e i j =>
      exact ⟨Petal.pair e i j,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hxn (pair_mem_placed.2 h)⟩, rfl⟩
    | _ => simp [Elem.petal] at hx

/-- The leftover petals have the same extension count in the gadget and on their own. -/
theorem extCount_leftover (k : V → Fin r) :
    extCount (prec left right) (univ.filter (fun x : Elem V E r p s =>
        x.petal = true ∧ x ∉ lowerSetK k ∪ upperSet k ∪ pairSet left right k)) =
      extCount (Petal.lt left right) (Petal.trash left right k) := by
  rw [← map_trash]
  exact extCount_map _ _ _ _ fun a _ b _ => Petal.prec_toElem a b

omit [DecidableEq V] [DecidableEq E] in
/-- The petals of the gadget are the image of the petal poset. -/
theorem card_petals :
    (univ.filter (fun x : Elem V E r p s => x.petal = true)).card =
      Fintype.card (Petal V E r) := by
  have h : univ.filter (fun x : Elem V E r p s => x.petal = true) =
      (univ : Finset (Petal V E r)).map Petal.toElemEmb := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, hx⟩
      cases x with
      | lower w i => exact ⟨Petal.lower w i, Finset.mem_univ _, rfl⟩
      | upper w i => exact ⟨Petal.upper w i, Finset.mem_univ _, rfl⟩
      | pair e i j => exact ⟨Petal.pair e i j, Finset.mem_univ _, rfl⟩
      | _ => simp [Elem.petal] at hx
    · rintro ⟨a, -, rfl⟩
      exact ⟨Finset.mem_univ _, Petal.petal_toElem a⟩
  rw [h, Finset.card_map, Finset.card_univ]

end Embed

end HasseTreedepth
