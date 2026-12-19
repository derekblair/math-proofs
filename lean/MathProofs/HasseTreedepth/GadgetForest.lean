import MathProofs.HasseTreedepth.Treedepth
import MathProofs.HasseTreedepth.Gadget
import MathProofs.HasseTreedepth.Colorings

/-!
# An elimination forest for the gadget

Given an elimination forest `F` of depth `d` for the source graph, `gadgetForest F` is an
elimination forest of depth `r d + 2 r + 6` for the generating graph of the gadget, and so for
its Hasse diagram (`treedepthLE_hasse`).

The forest: the anchors and then the color tops form the global chain of `2 r + 4` elements,
ending at `globalTop`; sticks and color leaves hang below `globalTop`. Each source vertex `v`
becomes the chain `upper v 0, …, upper v (r - 1)`, hung below the last upper of its source
parent, or below `globalTop` for source roots. A lower hangs below its upper. A vertex stalk top
hangs below the last upper of its vertex and an edge stalk top below the last upper of the
deeper end of its edge (`tip`); stalk leaves and pairs hang below their stalk top.
-/

universe u v

namespace HasseTreedepth

open Elem

theorem mul_pred_add {r δ : ℕ} (h : 1 ≤ δ) : r * (δ - 1) + r = r * δ := by
  obtain ⟨δ, rfl⟩ : ∃ k, δ = k + 1 := ⟨δ - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ]

section Forest

variable {V : Type u} {E : Type v} {r p s : ℕ} {left right : E → V} {d : ℕ}

/-- The end of the global chain. -/
def globalTop : Elem V E r p s :=
  if h : 0 < r then colorTop ⟨r - 1, by omega⟩ else anchor ⟨r + 3, by omega⟩

/-- The last upper of `v` (the global top when there are no colors). -/
def lastUpper (v : V) : Elem V E r p s :=
  if h : 0 < r then upper v ⟨r - 1, by omega⟩ else globalTop

theorem lastUpper_pos (h : 0 < r) (v : V) :
    (lastUpper v : Elem V E r p s) = upper v ⟨r - 1, by omega⟩ := by
  simp only [lastUpper, h, ↓reduceDIte]

variable (F : ElimForest V (EdgeAdj left right) d)

open Classical in
/-- The deeper end of an edge in the source forest. -/
noncomputable def tip (e : E) : V :=
  if Anc F.parent (left e) (right e) then left e else right e

theorem anc_tip_left (e : E) : Anc F.parent (tip F e) (left e) := by
  unfold tip
  split_ifs with h
  · exact Relation.ReflTransGen.refl
  · exact (F.comparable _ _ ⟨e, Or.inl ⟨rfl, rfl⟩⟩).resolve_left h

theorem anc_tip_right (e : E) : Anc F.parent (tip F e) (right e) := by
  unfold tip
  split_ifs with h
  · exact h
  · exact Relation.ReflTransGen.refl

/-- Parents in the gadget forest. -/
noncomputable def gParent : Elem V E r p s → Option (Elem V E r p s)
  | anchor i =>
    if h : (i : ℕ) = 0 then none else some (anchor ⟨i - 1, by have := i.isLt; omega⟩)
  | colorTop i =>
    if h : (i : ℕ) = 0 then some (anchor ⟨r + 3, by omega⟩)
    else some (colorTop ⟨i - 1, by have := i.isLt; omega⟩)
  | stick _ _ => some globalTop
  | colorLeaf _ _ => some globalTop
  | upper v i =>
    if h : (i : ℕ) = 0 then (F.parent v).elim (some globalTop) (fun w => some (lastUpper w))
    else some (upper v ⟨i - 1, by have := i.isLt; omega⟩)
  | lower v i => some (upper v i)
  | vertexTop v => some (lastUpper v)
  | vertexLeaf v _ => some (vertexTop v)
  | edgeTop e => some (lastUpper (tip F e))
  | edgeLeaf e _ => some (edgeTop e)
  | pair e _ _ => some (edgeTop e)

/-- Depths in the gadget forest. -/
noncomputable def gDepth : Elem V E r p s → ℕ
  | anchor i => i + 1
  | colorTop i => r + 5 + i
  | stick _ _ => 2 * r + 5
  | colorLeaf _ _ => 2 * r + 5
  | upper v i => 2 * r + 5 + r * (F.depth v - 1) + i
  | lower v i => 2 * r + 6 + r * (F.depth v - 1) + i
  | vertexTop v => 2 * r + 5 + r * F.depth v
  | vertexLeaf v _ => 2 * r + 6 + r * F.depth v
  | edgeTop e => 2 * r + 5 + r * F.depth (tip F e)
  | edgeLeaf e _ => 2 * r + 6 + r * F.depth (tip F e)
  | pair e _ _ => 2 * r + 6 + r * F.depth (tip F e)

theorem gDepth_globalTop : gDepth F (globalTop : Elem V E r p s) = 2 * r + 4 := by
  unfold globalTop
  split_ifs with h
  · have : gDepth F (colorTop ⟨r - 1, by omega⟩ : Elem V E r p s) = r + 5 + (r - 1) := rfl
    omega
  · have : gDepth F (anchor ⟨r + 3, by omega⟩ : Elem V E r p s) = r + 3 + 1 := rfl
    omega

theorem gDepth_lastUpper (v : V) :
    gDepth F (lastUpper v : Elem V E r p s) = 2 * r + 4 + r * F.depth v := by
  by_cases h : 0 < r
  · rw [lastUpper_pos h]
    have h1 : gDepth F (upper v ⟨r - 1, by omega⟩ : Elem V E r p s) =
        2 * r + 5 + r * (F.depth v - 1) + (r - 1) := rfl
    have h2 := mul_pred_add (r := r) (F.depth_pos v)
    omega
  · have h0 : r = 0 := by omega
    have h1 : (lastUpper v : Elem V E r p s) = globalTop := by
      simp only [lastUpper, h, ↓reduceDIte]
    rw [h1, gDepth_globalTop, h0, Nat.zero_mul]

theorem gParent_eq_none {x : Elem V E r p s} (hx : gParent F x = none) :
    ∃ i : Fin (r + 4), x = anchor i ∧ (i : ℕ) = 0 := by
  cases x with
  | anchor i =>
    by_cases h : (i : ℕ) = 0
    · exact ⟨i, rfl, h⟩
    · simp [gParent, h] at hx
  | colorTop i => by_cases h : (i : ℕ) = 0 <;> simp [gParent, h] at hx
  | upper v i =>
    by_cases h : (i : ℕ) = 0
    · cases hv : F.parent v <;> simp [gParent, h, hv] at hx
    · simp [gParent, h] at hx
  | _ => simp [gParent] at hx

theorem gDepth_root {x : Elem V E r p s} (hx : gParent F x = none) : gDepth F x = 1 := by
  obtain ⟨i, rfl, hi⟩ := gParent_eq_none F hx
  show (i : ℕ) + 1 = 1
  omega

theorem gDepth_parent {x y : Elem V E r p s} (hxy : gParent F x = some y) :
    gDepth F x = gDepth F y + 1 := by
  have hG := gDepth_globalTop F (V := V) (E := E) (r := r) (p := p) (s := s)
  cases x with
  | anchor i =>
    by_cases h : (i : ℕ) = 0
    · simp [gParent, h] at hxy
    · simp only [gParent, h, ↓reduceDIte, Option.some.injEq] at hxy
      subst hxy
      show (i : ℕ) + 1 = (i - 1) + 1 + 1
      omega
  | colorTop i =>
    by_cases h : (i : ℕ) = 0
    · simp only [gParent, h, ↓reduceDIte, Option.some.injEq] at hxy
      subst hxy
      show r + 5 + (i : ℕ) = r + 3 + 1 + 1
      omega
    · simp only [gParent, h, ↓reduceDIte, Option.some.injEq] at hxy
      subst hxy
      show r + 5 + (i : ℕ) = r + 5 + (i - 1) + 1
      omega
  | stick j a =>
    obtain rfl : globalTop = y := Option.some.inj hxy
    show 2 * r + 5 = gDepth F globalTop + 1
    omega
  | colorLeaf i a =>
    obtain rfl : globalTop = y := Option.some.inj hxy
    show 2 * r + 5 = gDepth F globalTop + 1
    omega
  | upper v i =>
    by_cases h : (i : ℕ) = 0
    · cases hv : F.parent v with
      | none =>
        have hy : globalTop = y := by simpa [gParent, h, hv] using hxy
        subst hy
        have h1 : r * (F.depth v - 1) = 0 := by rw [F.depth_root v hv, Nat.sub_self, Nat.mul_zero]
        show 2 * r + 5 + r * (F.depth v - 1) + (i : ℕ) = gDepth F globalTop + 1
        omega
      | some w =>
        have hy : lastUpper w = y := by simpa [gParent, h, hv] using hxy
        subst hy
        have h1 : r * (F.depth v - 1) = r * F.depth w := by
          rw [F.depth_parent v w hv, Nat.add_sub_cancel]
        have h2 := gDepth_lastUpper F (r := r) (p := p) (s := s) w
        show 2 * r + 5 + r * (F.depth v - 1) + (i : ℕ) = gDepth F (lastUpper w) + 1
        omega
    · simp only [gParent, h, ↓reduceDIte, Option.some.injEq] at hxy
      subst hxy
      show 2 * r + 5 + r * (F.depth v - 1) + (i : ℕ) =
        2 * r + 5 + r * (F.depth v - 1) + (i - 1) + 1
      omega
  | lower v i =>
    obtain rfl : upper v i = y := Option.some.inj hxy
    show 2 * r + 6 + r * (F.depth v - 1) + (i : ℕ) = 2 * r + 5 + r * (F.depth v - 1) + i + 1
    omega
  | vertexTop v =>
    obtain rfl : lastUpper v = y := Option.some.inj hxy
    have h2 := gDepth_lastUpper F (r := r) (p := p) (s := s) v
    show 2 * r + 5 + r * F.depth v = gDepth F (lastUpper v) + 1
    omega
  | vertexLeaf v a =>
    obtain rfl : vertexTop v = y := Option.some.inj hxy
    show 2 * r + 6 + r * F.depth v = 2 * r + 5 + r * F.depth v + 1
    omega
  | edgeTop e =>
    obtain rfl : lastUpper (tip F e) = y := Option.some.inj hxy
    have h2 := gDepth_lastUpper F (r := r) (p := p) (s := s) (tip F e)
    show 2 * r + 5 + r * F.depth (tip F e) = gDepth F (lastUpper (tip F e)) + 1
    omega
  | edgeLeaf e a =>
    obtain rfl : edgeTop e = y := Option.some.inj hxy
    show 2 * r + 6 + r * F.depth (tip F e) = 2 * r + 5 + r * F.depth (tip F e) + 1
    omega
  | pair e i j =>
    obtain rfl : edgeTop e = y := Option.some.inj hxy
    show 2 * r + 6 + r * F.depth (tip F e) = 2 * r + 5 + r * F.depth (tip F e) + 1
    omega

theorem gDepth_le (x : Elem V E r p s) : gDepth F x ≤ r * d + 2 * r + 6 := by
  cases x with
  | anchor i =>
    show (i : ℕ) + 1 ≤ _
    have := i.isLt
    omega
  | colorTop i =>
    show r + 5 + (i : ℕ) ≤ _
    have := i.isLt
    omega
  | stick j a =>
    show 2 * r + 5 ≤ _
    omega
  | colorLeaf i a =>
    show 2 * r + 5 ≤ _
    omega
  | upper v i =>
    show 2 * r + 5 + r * (F.depth v - 1) + (i : ℕ) ≤ _
    have h1 := mul_pred_add (r := r) (F.depth_pos v)
    have h2 := Nat.mul_le_mul_left r (F.depth_le v)
    have := i.isLt
    omega
  | lower v i =>
    show 2 * r + 6 + r * (F.depth v - 1) + (i : ℕ) ≤ _
    have h1 := mul_pred_add (r := r) (F.depth_pos v)
    have h2 := Nat.mul_le_mul_left r (F.depth_le v)
    have := i.isLt
    omega
  | vertexTop v =>
    show 2 * r + 5 + r * F.depth v ≤ _
    have h2 := Nat.mul_le_mul_left r (F.depth_le v)
    omega
  | vertexLeaf v a =>
    show 2 * r + 6 + r * F.depth v ≤ _
    have h2 := Nat.mul_le_mul_left r (F.depth_le v)
    omega
  | edgeTop e =>
    show 2 * r + 5 + r * F.depth (tip F e) ≤ _
    have h2 := Nat.mul_le_mul_left r (F.depth_le (tip F e))
    omega
  | edgeLeaf e a =>
    show 2 * r + 6 + r * F.depth (tip F e) ≤ _
    have h2 := Nat.mul_le_mul_left r (F.depth_le (tip F e))
    omega
  | pair e i j =>
    show 2 * r + 6 + r * F.depth (tip F e) ≤ _
    have h2 := Nat.mul_le_mul_left r (F.depth_le (tip F e))
    omega

/-! ### Ancestors -/

theorem anc_anchor (i : ℕ) (hi : i < r + 4) : ∀ (j : ℕ) (hj : j < r + 4), i ≤ j →
    Anc (gParent F) (anchor ⟨j, hj⟩ : Elem V E r p s) (anchor ⟨i, hi⟩)
  | 0, _, hij => by
    obtain rfl : i = 0 := by omega
    exact Relation.ReflTransGen.refl
  | j + 1, hj, hij => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (by simp [gParent])
        (anc_anchor i hi j (by omega) (by omega))

theorem anc_colorTop_anchor : ∀ (j : ℕ) (hj : j < r),
    Anc (gParent F) (colorTop ⟨j, hj⟩ : Elem V E r p s) (anchor ⟨r + 3, by omega⟩)
  | 0, _ => Relation.ReflTransGen.single (by simp [gParent])
  | j + 1, hj => Relation.ReflTransGen.head (by simp [gParent]) (anc_colorTop_anchor j (by omega))

theorem anc_colorTop (i : ℕ) (hi : i < r) : ∀ (j : ℕ) (hj : j < r), i ≤ j →
    Anc (gParent F) (colorTop ⟨j, hj⟩ : Elem V E r p s) (colorTop ⟨i, hi⟩)
  | 0, _, hij => by
    obtain rfl : i = 0 := by omega
    exact Relation.ReflTransGen.refl
  | j + 1, hj, hij => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (by simp [gParent])
        (anc_colorTop i hi j (by omega) (by omega))

theorem anc_upper (v : V) (i : ℕ) (hi : i < r) : ∀ (j : ℕ) (hj : j < r), i ≤ j →
    Anc (gParent F) (upper v ⟨j, hj⟩ : Elem V E r p s) (upper v ⟨i, hi⟩)
  | 0, _, hij => by
    obtain rfl : i = 0 := by omega
    exact Relation.ReflTransGen.refl
  | j + 1, hj, hij => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (by simp [gParent])
        (anc_upper v i hi j (by omega) (by omega))

theorem anc_upper_fin (v : V) {i j : Fin r} (h : i ≤ j) :
    Anc (gParent F) (upper v j : Elem V E r p s) (upper v i) :=
  anc_upper F v i i.isLt j j.isLt h

theorem anc_globalTop_anchor (k : Fin (r + 4)) :
    Anc (gParent F) (globalTop : Elem V E r p s) (anchor k) := by
  unfold globalTop
  split_ifs with h
  · exact (anc_colorTop_anchor F (r - 1) (by omega)).trans
      (anc_anchor F k k.isLt (r + 3) (by omega) (by omega))
  · exact anc_anchor F k k.isLt (r + 3) (by omega) (by omega)

theorem anc_globalTop_colorTop (k : Fin r) :
    Anc (gParent F) (globalTop : Elem V E r p s) (colorTop k) := by
  unfold globalTop
  split_ifs with h
  · exact anc_colorTop F k k.isLt (r - 1) (by omega) (by omega)
  · exact absurd k.isLt (by omega)

theorem anc_colorTop_anchor' (i : Fin r) (k : Fin (r + 4)) :
    Anc (gParent F) (colorTop i : Elem V E r p s) (anchor k) :=
  (anc_colorTop_anchor F i i.isLt).trans (anc_anchor F k k.isLt (r + 3) (by omega) (by omega))

theorem anc_upper_globalTop (v : V) (i : Fin r) :
    Anc (gParent F) (upper v i : Elem V E r p s) globalTop := by
  induction hδ : F.depth v using Nat.strong_induction_on generalizing v i with
  | _ n ih =>
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    refine (anc_upper F v 0 hr i i.isLt (Nat.zero_le _)).trans ?_
    cases hv : F.parent v with
    | none => exact Relation.ReflTransGen.single (by simp [gParent, hv])
    | some w =>
      have hw : F.depth w < n := by
        have := F.depth_parent v w hv
        omega
      refine Relation.ReflTransGen.head (b := lastUpper w) (by simp [gParent, hv]) ?_
      rw [lastUpper_pos hr]
      exact ih _ hw w _ rfl

theorem anc_lastUpper_globalTop (v : V) :
    Anc (gParent F) (lastUpper v : Elem V E r p s) globalTop := by
  by_cases h : 0 < r
  · rw [lastUpper_pos h]
    exact anc_upper_globalTop F v _
  · have h1 : (lastUpper v : Elem V E r p s) = globalTop := by
      simp only [lastUpper, h, ↓reduceDIte]
    rw [h1]
    exact Relation.ReflTransGen.refl

theorem anc_lastUpper_upper (v : V) (i : Fin r) :
    Anc (gParent F) (lastUpper v : Elem V E r p s) (upper v i) := by
  rw [lastUpper_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)]
  exact anc_upper F v i i.isLt (r - 1) _ (by have := i.isLt; omega)

/-- Uppers follow the source forest. -/
theorem anc_upper_of_anc {v w : V} (hvw : Anc F.parent v w) :
    ∀ i j : Fin r, (v = w → j ≤ i) →
      Anc (gParent F) (upper v i : Elem V E r p s) (upper w j) := by
  induction hvw using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun i j hij => anc_upper_fin F _ (hij rfl)
  | @head a c hac _ ih =>
    intro i j _
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    refine (anc_upper F _ 0 hr i i.isLt (Nat.zero_le _)).trans ?_
    refine Relation.ReflTransGen.head (b := upper c ⟨r - 1, by omega⟩)
      (by simp [gParent, hac, lastUpper_pos hr]) ?_
    exact ih ⟨r - 1, by omega⟩ j fun _ => by
      show (j : ℕ) ≤ r - 1
      have := j.isLt
      omega

theorem anc_stick (j : Fin (r + 2)) (a : Fin (p - 1)) :
    Anc (gParent F) (stick j a : Elem V E r p s) globalTop := Relation.ReflTransGen.single rfl

theorem anc_colorLeaf (i : Fin r) (a : Fin (p - s - 1)) :
    Anc (gParent F) (colorLeaf i a : Elem V E r p s) globalTop := Relation.ReflTransGen.single rfl

theorem anc_lower (v : V) (i : Fin r) :
    Anc (gParent F) (lower v i : Elem V E r p s) globalTop :=
  Relation.ReflTransGen.head rfl (anc_upper_globalTop F v i)

theorem anc_vertexTop (v : V) :
    Anc (gParent F) (vertexTop v : Elem V E r p s) globalTop :=
  Relation.ReflTransGen.head rfl (anc_lastUpper_globalTop F v)

theorem anc_vertexLeaf (v : V) (a : Fin (p - 2)) :
    Anc (gParent F) (vertexLeaf v a : Elem V E r p s) globalTop :=
  Relation.ReflTransGen.head rfl (anc_vertexTop F v)

theorem anc_edgeTop (e : E) :
    Anc (gParent F) (edgeTop e : Elem V E r p s) globalTop :=
  Relation.ReflTransGen.head rfl (anc_lastUpper_globalTop F _)

theorem anc_edgeLeaf (e : E) (a : Fin (p - 2)) :
    Anc (gParent F) (edgeLeaf e a : Elem V E r p s) globalTop :=
  Relation.ReflTransGen.head rfl (anc_edgeTop F e)

theorem anc_pair (e : E) (i j : Fin r) :
    Anc (gParent F) (pair e i j : Elem V E r p s) globalTop :=
  Relation.ReflTransGen.head rfl (anc_edgeTop F e)

/-- Every generating pair is comparable in the forest. -/
theorem gen_comparable {x y : Elem V E r p s} (h : Gen left right x y) :
    Anc (gParent F) x y ∨ Anc (gParent F) y x := by
  cases h with
  | anchorNext i =>
    exact Or.inr (anc_anchor F _ _ _ _ (by simp))
  | stickIn j a => exact Or.inr ((anc_stick F j a).trans (anc_globalTop_anchor F _))
  | stickOut j a => exact Or.inl ((anc_stick F j a).trans (anc_globalTop_anchor F _))
  | colorIn i a => exact Or.inr ((anc_colorLeaf F i a).trans (anc_globalTop_anchor F _))
  | colorEmptyIn i _ => exact Or.inr (anc_colorTop_anchor' F i _)
  | colorOwn i a => exact Or.inl ((anc_colorLeaf F i a).trans (anc_globalTop_colorTop F i))
  | colorOut i => exact Or.inl (anc_colorTop_anchor' F i _)
  | vertexIn w a => exact Or.inr ((anc_vertexLeaf F w a).trans (anc_globalTop_anchor F _))
  | vertexEmptyIn w _ => exact Or.inr ((anc_vertexTop F w).trans (anc_globalTop_anchor F _))
  | vertexOwn w a => exact Or.inl (Relation.ReflTransGen.single rfl)
  | vertexOut w => exact Or.inl ((anc_vertexTop F w).trans (anc_globalTop_anchor F _))
  | edgeIn e a => exact Or.inr ((anc_edgeLeaf F e a).trans (anc_globalTop_anchor F _))
  | edgeEmptyIn e _ => exact Or.inr ((anc_edgeTop F e).trans (anc_globalTop_anchor F _))
  | edgeOwn e a => exact Or.inl (Relation.ReflTransGen.single rfl)
  | edgeOut e => exact Or.inl ((anc_edgeTop F e).trans (anc_globalTop_anchor F _))
  | colorLower w i => exact Or.inr ((anc_lower F w i).trans (anc_globalTop_colorTop F i))
  | lowerUpper w i => exact Or.inl (Relation.ReflTransGen.single rfl)
  | vertexUpper w i =>
    exact Or.inl (Relation.ReflTransGen.head rfl (anc_lastUpper_upper F w i))
  | lowerBound w i => exact Or.inl ((anc_lower F w i).trans (anc_globalTop_anchor F _))
  | upperBound w i =>
    exact Or.inl ((anc_upper_globalTop F w i).trans (anc_globalTop_anchor F _))
  | edgePair e i j => exact Or.inr (Relation.ReflTransGen.single rfl)
  | leftPair e i j =>
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    refine Or.inr (Relation.ReflTransGen.head rfl (Relation.ReflTransGen.head rfl ?_))
    rw [lastUpper_pos hr]
    exact anc_upper_of_anc F (anc_tip_left F e) _ _ fun _ => by
      show (i : ℕ) ≤ r - 1
      have := i.isLt
      omega
  | rightPair e i j =>
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    refine Or.inr (Relation.ReflTransGen.head rfl (Relation.ReflTransGen.head rfl ?_))
    rw [lastUpper_pos hr]
    exact anc_upper_of_anc F (anc_tip_right F e) _ _ fun _ => by
      show (j : ℕ) ≤ r - 1
      have := j.isLt
      omega
  | pairBound e i j => exact Or.inl ((anc_pair F e i j).trans (anc_globalTop_anchor F _))
  | sameColorGuard e i => exact Or.inr ((anc_pair F e i i).trans (anc_globalTop_anchor F _))

/-- The gadget forest: an elimination forest of depth `r d + 2 r + 6` for the generating
graph. -/
noncomputable def gadgetForest : ElimForest (Elem V E r p s)
    (fun x y => Gen left right x y ∨ Gen left right y x) (r * d + 2 * r + 6) where
  parent := gParent F
  depth := gDepth F
  depth_root _ h := gDepth_root F h
  depth_parent _ _ h := gDepth_parent F h
  depth_le := gDepth_le F
  comparable _ _ h := h.elim (gen_comparable F) fun h => (gen_comparable F h).symm

end Forest

/-- **Hasse treedepth.** If the source graph has treedepth at most `d`, the Hasse diagram of the
gadget poset has treedepth at most `r d + 2 r + 6`, for every `p` and `s`. -/
theorem treedepthLE_hasse {V : Type u} {E : Type v} {left right : E → V} {r p s d : ℕ}
    (h : TreedepthLE (EdgeAdj left right) d) :
    TreedepthLE (HasseAdj (prec left right : Elem V E r p s → Elem V E r p s → Prop))
      (r * d + 2 * r + 6) :=
  let ⟨F⟩ := h
  ⟨(gadgetForest F).mono (fun _ _ h => Or.inl (hasseAdj_transGen h)) le_rfl⟩

end HasseTreedepth
