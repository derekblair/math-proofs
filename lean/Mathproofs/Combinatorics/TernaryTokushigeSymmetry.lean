import Mathproofs.Combinatorics.TernaryTokushigeProduct

/-!
# Tokushige's problem: symmetries of the first three centres

Adding a constant to one centre permutes the symbol counts of its difference words cyclically,
and negating every centre together with the word swaps two symbol counts. The band form of
`TokushigeProblem.g3_lt_iff` sees neither (`g3_shift_lt`, `g3_neg_lt`). On the nine-type profile
of the first three centres (`TokushigeProduct.profile`) these symmetries permute the types:

* adding `d₁` to `u₁` and `d₂` to `u₂` translates the type `(y, z)` to `(y + d₁, z + d₂)`
  (`profile_shift`);
* negating every centre negates both coordinates (`profile_neg`).

`exists_normal_form`: suitable translations of `u₁, u₂`, followed if necessary by a negation of
every centre, bring the profile into normal form (`NormalForm`): type `0` has the largest
count, and the counts of the types `1, 3, 4, 5` are lexicographically at least those of their
negatives `2, 6, 8, 7`.
-/

namespace TokushigeSymmetry
open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct OneCenterBudget

/-! ## Symbol counts under translation and negation -/

/-- The word `-v`. -/
def negWord (v : Word) : Word := v.map negDigit

theorem negWord_length (v : Word) : (negWord v).length = v.length := by simp [negWord]

theorem negWord_negWord (v : Word) : negWord (negWord v) = v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp only [negWord, List.map_cons] at ih ⊢
    rw [ih]
    cases x <;> rfl

/-- The cyclic shift of symbol counts caused by adding `d` to a word. -/
def rotC : Digit → ColorCounts → ColorCounts
  | .a, h => h
  | .b, (x, y, z) => (z, x, y)
  | .c, (x, y, z) => (y, z, x)

theorem wordCounts_cons' (x : Digit) (w : Word) :
    wordCounts (x :: w) =
      ((wordCounts w).1 + (if x = .a then 1 else 0), (wordCounts w).2.1 + (if x = .b then 1 else 0),
        (wordCounts w).2.2 + (if x = .c then 1 else 0)) := by
  cases x <;> simp [wordCounts, tally, count, bit, Nat.add_comm]

theorem wordCounts_shift (d : Digit) (x : Word) :
    wordCounts (shiftWord d x) = rotC d (wordCounts x) := by
  induction x with
  | nil => cases d <;> rfl
  | cons y ys ih =>
    have e : shiftWord d (y :: ys) = addDigit y d :: shiftWord d ys := rfl
    rw [e, wordCounts_cons', wordCounts_cons', ih]
    rcases hw : wordCounts ys with ⟨p, q, r⟩
    cases d <;> cases y <;> simp [rotC, addDigit]

theorem wordCounts_neg (x : Word) :
    wordCounts (negWord x) = ((wordCounts x).1, (wordCounts x).2.2, (wordCounts x).2.1) := by
  induction x with
  | nil => rfl
  | cons y ys ih =>
    have e : negWord (y :: ys) = negDigit y :: negWord ys := rfl
    rw [e, wordCounts_cons', wordCounts_cons', ih]
    cases y <;> simp [negDigit]

theorem good_rotC (k i : Nat) (d : Digit) (h : ColorCounts) : good k i (rotC d h) = good k i h := by
  rcases h with ⟨x, y, z⟩
  cases d <;> simp only [rotC, good] <;>
    cases goodColor k i x <;> cases goodColor k i y <;> cases goodColor k i z <;> rfl

theorem good_swap (k i : Nat) (x y z : Nat) : good k i (x, z, y) = good k i (x, y, z) := by
  simp only [good]
  cases goodColor k i x <;> cases goodColor k i y <;> cases goodColor k i z <;> rfl

theorem differenceWord_shift_left (d : Digit) :
    ∀ u w : Word, differenceWord (shiftWord d u) w = shiftWord (negDigit d) (differenceWord u w)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    have ih := differenceWord_shift_left d xs ys
    show diff (addDigit x d) y :: differenceWord (shiftWord d xs) ys =
      addDigit (diff x y) (negDigit d) :: shiftWord (negDigit d) (differenceWord xs ys)
    rw [ih]
    congr 1
    cases x <;> cases y <;> cases d <;> rfl

theorem differenceWord_shift_right (d : Digit) :
    ∀ u v : Word, differenceWord u (shiftWord d v) = shiftWord d (differenceWord u v)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    have ih := differenceWord_shift_right d xs ys
    show diff x (addDigit y d) :: differenceWord xs (shiftWord d ys) =
      addDigit (diff x y) d :: shiftWord d (differenceWord xs ys)
    rw [ih]
    congr 1
    cases x <;> cases y <;> cases d <;> rfl

theorem differenceWord_neg :
    ∀ u w : Word, differenceWord (negWord u) (negWord w) = negWord (differenceWord u w)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    have ih := differenceWord_neg xs ys
    show diff (negDigit x) (negDigit y) :: differenceWord (negWord xs) (negWord ys) =
      negDigit (diff x y) :: negWord (differenceWord xs ys)
    rw [ih]
    congr 1
    cases x <;> cases y <;> rfl

/-- **Translating one centre** does not change whether a word is good for it. -/
theorem g3_shift_lt (k i : Nat) (d : Digit) (u w : Word) (hu : u.length = 3 * k + 1)
    (hw : w.length = 3 * k + 1) :
    g3 (3 * k + 1) (shiftWord d u) w < 3 * i ↔ g3 (3 * k + 1) u w < 3 * i := by
  rw [g3_lt_iff k i _ w (by rw [shiftWord_length, hu]) hw, g3_lt_iff k i u w hu hw,
    differenceWord_shift_left, wordCounts_shift, good_rotC]

/-- **Negating a centre and the word** does not change whether the word is good for it. -/
theorem g3_neg_lt (k i : Nat) (u w : Word) (hu : u.length = 3 * k + 1)
    (hw : w.length = 3 * k + 1) :
    g3 (3 * k + 1) (negWord u) (negWord w) < 3 * i ↔ g3 (3 * k + 1) u w < 3 * i := by
  rw [g3_lt_iff k i _ _ (by rw [negWord_length, hu]) (by rw [negWord_length, hw]),
    g3_lt_iff k i u w hu hw, differenceWord_neg, wordCounts_neg]
  rcases wordCounts (differenceWord u w) with ⟨x, y, z⟩
  show good k i (x, z, y) = true ↔ good k i (x, y, z) = true
  rw [good_swap]

/-! ## Solvable centre sequences -/

/-- The conclusion of `TokushigeProblem.Statement k` for one centre sequence. -/
def Solvable (k : Nat) (u : Fin (3 * k + 1) → Word) : Prop :=
  ∃ w : Word, w.length = 3 * k + 1 ∧ ∀ j : Fin (3 * k + 1), g3 (3 * k + 1) (u j) w < 3 * (j.val + 1)

/-- Translate the centres by the constants `c j`. -/
def shiftAll {n : Nat} (c : Fin n → Digit) (u : Fin n → Word) : Fin n → Word :=
  fun j => shiftWord (c j) (u j)

/-- Negate every centre. -/
def negAll {n : Nat} (u : Fin n → Word) : Fin n → Word := fun j => negWord (u j)

theorem solvable_of_shiftAll (k : Nat) (c : Fin (3 * k + 1) → Digit) (u : Fin (3 * k + 1) → Word)
    (hu : ∀ j, (u j).length = 3 * k + 1) (h : Solvable k (shiftAll c u)) : Solvable k u := by
  obtain ⟨w, hw, hg⟩ := h
  exact ⟨w, hw, fun j => (g3_shift_lt k (j.val + 1) (c j) (u j) w (hu j) hw).mp (hg j)⟩

theorem solvable_of_negAll (k : Nat) (u : Fin (3 * k + 1) → Word)
    (hu : ∀ j, (u j).length = 3 * k + 1) (h : Solvable k (negAll u)) : Solvable k u := by
  obtain ⟨w, hw, hg⟩ := h
  refine ⟨negWord w, by rw [negWord_length, hw], fun j => ?_⟩
  have := hg j
  rw [show w = negWord (negWord w) from (negWord_negWord w).symm] at this
  exact (g3_neg_lt k (j.val + 1) (u j) (negWord w) (hu j) (by rw [negWord_length, hw])).mp this

/-! ## The action on types -/

/-- The type of a column after adding `d₁` to `u₁ - u₀` and `d₂` to `u₂ - u₀`. -/
def transType (d₁ d₂ : Digit) (t : Fin 9) : Fin 9 :=
  typeOf (addDigit (ofCode (t.val / 3)) d₁) (addDigit (ofCode (t.val % 3)) d₂)

/-- The type of a column after negating every centre. -/
def negType (t : Fin 9) : Fin 9 :=
  typeOf (negDigit (ofCode (t.val / 3))) (negDigit (ofCode (t.val % 3)))

theorem transType_typeOf (d₁ d₂ y z : Digit) :
    transType d₁ d₂ (typeOf y z) = typeOf (addDigit y d₁) (addDigit z d₂) := by
  cases y <;> cases z <;> rfl

theorem negType_typeOf (y z : Digit) : negType (typeOf y z) = typeOf (negDigit y) (negDigit z) := by
  cases y <;> cases z <;> rfl

theorem transType_inv (d₁ d₂ : Digit) (t : Fin 9) :
    transType d₁ d₂ (transType (negDigit d₁) (negDigit d₂) t) = t := by
  revert t; cases d₁ <;> cases d₂ <;> decide

theorem transType_inv' (d₁ d₂ : Digit) (t : Fin 9) :
    transType (negDigit d₁) (negDigit d₂) (transType d₁ d₂ t) = t := by
  revert t; cases d₁ <;> cases d₂ <;> decide

theorem negType_negType (t : Fin 9) : negType (negType t) = t := by
  revert t; decide

theorem negType_zero : negType 0 = 0 := by decide

theorem typesOf_shift (d₁ d₂ : Digit) :
    ∀ v2 v3 : Word,
      typesOf (shiftWord d₁ v2) (shiftWord d₂ v3) = (typesOf v2 v3).map (transType d₁ d₂)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: ys, z :: zs => by
    show typeOf (addDigit y d₁) (addDigit z d₂) :: typesOf (shiftWord d₁ ys) (shiftWord d₂ zs) =
      transType d₁ d₂ (typeOf y z) :: (typesOf ys zs).map (transType d₁ d₂)
    rw [typesOf_shift d₁ d₂ ys zs, transType_typeOf]

theorem typesOf_neg :
    ∀ v2 v3 : Word, typesOf (negWord v2) (negWord v3) = (typesOf v2 v3).map negType
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: ys, z :: zs => by
    show typeOf (negDigit y) (negDigit z) :: typesOf (negWord ys) (negWord zs) =
      negType (typeOf y z) :: (typesOf ys zs).map negType
    rw [typesOf_neg ys zs, negType_typeOf]

theorem count_map_inv (σ τ : Fin 9 → Fin 9) (h : ∀ t, σ (τ t) = t) (h' : ∀ t, τ (σ t) = t)
    (t : Fin 9) : ∀ l : List (Fin 9), (l.map σ).count t = l.count (τ t)
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.count_cons, List.count_cons, count_map_inv σ τ h h' t l]
    congr 1
    have e : (σ x = t) ↔ (x = τ t) := ⟨fun e => e ▸ (h' x).symm, fun e => e ▸ h t⟩
    by_cases hx : x = τ t
    · simp [hx, h]
    · have : σ x ≠ t := fun e' => hx (e.mp e')
      simp [hx, this]

/-- **Translating `u₁` by `d₁` and `u₂` by `d₂`** translates the types. -/
theorem profile_shift (d₁ d₂ : Digit) (u0 u1 u2 : Word) (t : Fin 9) :
    profile u0 (shiftWord d₁ u1) (shiftWord d₂ u2) t =
      profile u0 u1 u2 (transType (negDigit d₁) (negDigit d₂) t) := by
  unfold profile
  rw [differenceWord_shift_right, differenceWord_shift_right, typesOf_shift,
    count_map_inv _ _ (transType_inv d₁ d₂) (transType_inv' d₁ d₂)]

/-- **Negating every centre** negates the types. -/
theorem profile_neg (u0 u1 u2 : Word) (t : Fin 9) :
    profile (negWord u0) (negWord u1) (negWord u2) t = profile u0 u1 u2 (negType t) := by
  unfold profile
  rw [differenceWord_neg, differenceWord_neg, typesOf_neg,
    count_map_inv _ _ negType_negType negType_negType]

/-! ## Normal form -/

/-- `(a₁, a₂, a₃, a₄) ≥ (b₁, b₂, b₃, b₄)` lexicographically. -/
def Lex4 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Nat) : Prop :=
  b₁ < a₁ ∨ (b₁ = a₁ ∧ (b₂ < a₂ ∨ (b₂ = a₂ ∧ (b₃ < a₃ ∨ (b₃ = a₃ ∧ b₄ ≤ a₄)))))

theorem lex4_total (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Nat) :
    Lex4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ∨ Lex4 b₁ b₂ b₃ b₄ a₁ a₂ a₃ a₄ := by
  unfold Lex4
  omega

/-- **Normal form of a profile**: type `0` has the largest count, and the counts of the types
`1, 3, 4, 5` are lexicographically at least those of their negatives `2, 6, 8, 7`. -/
def NormalForm (n : Fin 9 → Nat) : Prop :=
  (∀ t, n t ≤ n 0) ∧ Lex4 (n 1) (n 3) (n 4) (n 5) (n 2) (n 6) (n 8) (n 7)

theorem exists_max_mem {α : Type} (f : α → Nat) :
    ∀ (a : α) (l : List α), ∃ x ∈ a :: l, ∀ y ∈ a :: l, f y ≤ f x
  | a, [] => ⟨a, List.mem_cons_self, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · simp at hy⟩
  | a, b :: l => by
    obtain ⟨x, hx, hmax⟩ := exists_max_mem f b l
    by_cases h : f a ≤ f x
    · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact hmax y hy
    · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax y hy) (by omega)

theorem exists_argmax (n : Fin 9 → Nat) : ∃ t₀, ∀ t, n t ≤ n t₀ := by
  obtain ⟨x, -, hx⟩ := exists_max_mem n 0 ((List.finRange 9).tail)
  refine ⟨x, fun t => hx t ?_⟩
  have : (0 : Fin 9) :: (List.finRange 9).tail = List.finRange 9 := rfl
  rw [this]
  exact List.mem_finRange t

theorem transType_zero (t : Fin 9) :
    transType (negDigit (negDigit (ofCode (t.val / 3)))) (negDigit (negDigit (ofCode (t.val % 3))))
      0 = t := by
  revert t; decide

/-- **Every profile has a normal form**: translations `d₁, d₂` of `u₁, u₂` and possibly a negation
of every centre bring it into normal form. -/
theorem exists_normal_form (u0 u1 u2 : Word) :
    ∃ (d₁ d₂ : Digit) (s : Bool),
      NormalForm (fun t => profile u0 u1 u2
        (transType (negDigit d₁) (negDigit d₂) (if s then negType t else t))) := by
  obtain ⟨t₀, ht₀⟩ := exists_argmax (profile u0 u1 u2)
  let d₁ := negDigit (ofCode (t₀.val / 3))
  let d₂ := negDigit (ofCode (t₀.val % 3))
  let n := fun t => profile u0 u1 u2 (transType (negDigit d₁) (negDigit d₂) t)
  have h0 : n 0 = profile u0 u1 u2 t₀ := by
    simp only [n, d₁, d₂]
    rw [transType_zero]
  have hmax : ∀ t, n t ≤ n 0 := fun t => by rw [h0]; exact ht₀ _
  rcases lex4_total (n 1) (n 3) (n 4) (n 5) (n 2) (n 6) (n 8) (n 7) with h | h
  · refine ⟨d₁, d₂, false, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨hmax, h⟩
  · refine ⟨d₁, d₂, true, ?_⟩
    simp only [ite_true]
    refine ⟨fun t => ?_, ?_⟩
    · show profile u0 u1 u2 (transType (negDigit d₁) (negDigit d₂) (negType t)) ≤
        profile u0 u1 u2 (transType (negDigit d₁) (negDigit d₂) (negType 0))
      rw [negType_zero]
      exact hmax (negType t)
    · have e1 : negType 1 = 2 := by decide
      have e2 : negType 2 = 1 := by decide
      have e3 : negType 3 = 6 := by decide
      have e4 : negType 4 = 8 := by decide
      have e5 : negType 5 = 7 := by decide
      have e6 : negType 6 = 3 := by decide
      have e7 : negType 7 = 5 := by decide
      have e8 : negType 8 = 4 := by decide
      show Lex4 (n (negType 1)) (n (negType 3)) (n (negType 4)) (n (negType 5)) (n (negType 2))
        (n (negType 6)) (n (negType 8)) (n (negType 7))
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
      exact h

end TokushigeSymmetry

#print axioms TokushigeSymmetry.g3_shift_lt
#print axioms TokushigeSymmetry.g3_neg_lt
#print axioms TokushigeSymmetry.solvable_of_shiftAll
#print axioms TokushigeSymmetry.solvable_of_negAll
#print axioms TokushigeSymmetry.profile_shift
#print axioms TokushigeSymmetry.profile_neg
#print axioms TokushigeSymmetry.exists_normal_form
