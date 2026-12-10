import MathProofs.PosetSharedMiddle.ACPP.PairSeq
import MathProofs.PosetSharedMiddle.ACPP.Promotion

/-!
# The linear inequality of Kahn and Saks

[FT93, Lemma 2.3], "proven in [7]" (= [KS84]): "for each `i ≥ 1`, `a_{i+1} ≤ a_i + a_{i+2}`
and `b_{i+1} ≤ b_i + b_{i+2}`", where `a_i = P[f(y) - f(x) = i]` for incomparable `x, y`
(`pairSeq_succ_le_add`; the statement for `b` is the same one with `x` and `y` exchanged).
[FT93, §4] proves it by an injection with the three cases below. In the third case [FT93]
shifts the elements above `x` (the map of its proof of Lemma 4.1, cited there as "Lemma 4.2");
the proof here uses promotion instead.

Write `D_j` for the linear extensions with `f(y) - f(x) = j`, and say that an element is free
on the left (right) in `L` when the element just before (after) it is incomparable to it.

* Moving `x` one place right injects `D_{i+1}` with `x` free on the right into `D_i` with `x`
  free on the left; moving `x` one place left injects `D_{i+1}` with `x` free on the left into
  `D_{i+2}` with `x` free on the right.
* Let `x` be free on neither side. Promotion of the run strictly between `x` and `y`,
  starting from the successor of `x`, which lies above `x`, is an injection
  (`Promotion.lean`); the carried element ends just before `y`, above `x` and hence
  incomparable to `y`. So promotion lands in `D_{i+1}` with `x` not free on the left and `y`
  free on the left (`prob_promote`), and moving `y` left then injects into `D_i` with `x` not
  free on the left.

Adding up: `a_{i+1} ≤ P[D_i, x free left] + P[D_{i+2}, x free right]
+ P[D_i, x not free left] = a_i + P[D_{i+2}, x free right] ≤ a_i + a_{i+2}`.
-/

namespace PosetSharedMiddle

universe u

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- `P[E] = P[E ∧ F] + P[E ∧ ¬F]`. -/
theorem prob_eq_add_and_not (E F : LinExt α → Prop) :
    prob E = (prob fun L => E L ∧ F L) + prob fun L => E L ∧ ¬ F L := by
  rw [← prob_or_of_disjoint (E := fun L => E L ∧ F L) (E' := fun L => E L ∧ ¬ F L)
    fun L h => h.2.2 h.1.2]
  exact prob_congr fun L => by tauto

/-- **Promotion between `x` and `y`.** If `f(y) - f(x) = i + 1` and `x` is free on neither
side, promotion of the run strictly between `x` and `y` gives, injectively, an extension with
the same `f(x)`, `f(y)`, with `x` not free on the left and `y` free on the left. -/
theorem prob_promote {x y : α} (hxy : Incomp x y) {i : ℕ} (hi : 1 ≤ i) :
    (prob fun L : LinExt α => ((L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1) ∧
        ¬ ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1) ≤
      prob fun L : LinExt α => ((L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1) ∧
        ∃ w, Incomp w y ∧ (L.1 y : ℕ) = L.1 w + 1 := by
  -- The successor `c` of `x`, and `i - 1` steps of promotion from it.
  have key : ∀ L : LinExt α, (L.1 y : ℕ) = L.1 x + (i + 1) →
      ∃ M : LinExt α, ∃ c d, (L.1 c : ℕ) = L.1 x + 1 ∧ PromSteps (i - 1) L c M d := by
    intro L hL
    have hlt := (L.1 y).isLt
    obtain ⟨c, hc⟩ : ∃ c, (L.1 c : ℕ) = L.1 x + 1 :=
      ⟨L.1.symm ⟨L.1 x + 1, by omega⟩, by rw [Equiv.apply_symm_apply]⟩
    obtain ⟨M, d, h⟩ := PromSteps.exists_of_lt (i - 1) L c (by omega)
    exact ⟨M, c, d, hc, h⟩
  -- What promotion preserves and what it produces.
  have hM : ∀ (L M : LinExt α) (c d : α), (L.1 y : ℕ) = L.1 x + (i + 1) →
      (L.1 c : ℕ) = L.1 x + 1 → PromSteps (i - 1) L c M d →
      (M.1 x : ℕ) = L.1 x ∧ (M.1 y : ℕ) = L.1 y ∧ (M.1 d : ℕ) = L.1 x + i := by
    intro L M c d hL hc h
    refine ⟨h.fix_lt x (by omega), h.fix_gt y (by omega), ?_⟩
    rw [h.pos]
    omega
  refine prob_le_of_injective
    (fun L => ⟨(key L.1 L.2.1.1).choose, ?_⟩) fun L₁ L₂ heq => ?_
  · obtain ⟨⟨hL, hnx⟩, hnp⟩ := L.2
    obtain ⟨c, d, hc, h⟩ := (key L.1 hL).choose_spec
    set M := (key L.1 hL).choose
    obtain ⟨hMx, hMy, hMd⟩ := hM L.1 M c d hL hc h
    -- `x < c`: the successor of `x` is not incomparable to it.
    have hxc : x ≤ c := by
      by_contra hn
      refine hnx ⟨c, ⟨hn, fun hcx => ?_⟩, hc⟩
      have : (L.1.1 c : ℕ) ≤ L.1.1 x := L.1.2.monotone hcx
      omega
    have hxd : x ≤ d := hxc.trans h.le
    refine ⟨⟨by omega, ?_⟩, d, ⟨fun hdy => hxy.1 (hxd.trans hdy), fun hyd => ?_⟩, by omega⟩
    · rintro ⟨u, hux, hu⟩
      have hu' := h.fix_lt' (w := u) (by omega)
      exact hnp ⟨u, hux, by omega⟩
    · have : (M.1 y : ℕ) ≤ M.1 d := M.2.monotone hyd
      omega
  · have heq' := congrArg Subtype.val heq
    obtain ⟨c₁, d₁, hc₁, h₁⟩ := (key L₁.1 L₁.2.1.1).choose_spec
    obtain ⟨c₂, d₂, hc₂, h₂⟩ := (key L₂.1 L₂.2.1.1).choose_spec
    simp only at heq'
    rw [heq'] at h₁
    have hx₁ := (hM _ _ _ _ L₁.2.1.1 hc₁ h₁).1
    have hx₂ := (hM _ _ _ _ L₂.2.1.1 hc₂ h₂).1
    exact Subtype.ext (PromSteps.inj _ h₁ h₂ (by omega)).1

/-- **[FT93, Lemma 2.3]** ([KS84]): for incomparable `x, y` and `i ≥ 1`,
`a_{i+1} ≤ a_i + a_{i+2}`, where `a_i = P[f(y) - f(x) = i]`. -/
theorem pairSeq_succ_le_add {x y : α} (hxy : Incomp x y) {i : ℕ} (hi : 1 ≤ i) :
    pairSeq x y (i + 1) ≤ pairSeq x y i + pairSeq x y (i + 2) := by
  have hyx : y ≠ x := hxy.ne.symm
  -- Split `a_{i+1}`: `x` free on the right; else free on the left; else neither.
  have e1 : pairSeq x y (i + 1) =
      (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1) +
      prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1 :=
    prob_eq_add_and_not _ _
  have e2 : (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1) =
      (prob fun L : LinExt α => ((L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1) ∧
        ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1) +
      prob fun L : LinExt α => ((L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1) ∧
        ¬ ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1 :=
    prob_eq_add_and_not _ _
  -- Split `a_i` and `a_{i+2}` by whether `x` is free on the left, resp. right.
  have ei : pairSeq x y i =
      (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + i ∧
        ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1) +
      prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + i ∧
        ¬ ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1 :=
    prob_eq_add_and_not _ _
  have ei2 : pairSeq x y (i + 2) =
      (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 2) ∧
        ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1) +
      prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 2) ∧
        ¬ ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1 :=
    prob_eq_add_and_not _ _
  -- `x` free on the right: move `x` right.
  have s1 : (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1) ≤
      prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + i ∧
        ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1 := by
    refine prob_le_of_swap_next (E := fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 1))
      fun L w hxw hadj hL => ?_
    obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hxw hadj
    have hyw : y ≠ w := fun e => by rw [e] at hL; omega
    exact ⟨by rw [h3 y hyx hyw, h1]; omega, w, hxw.symm, by rw [h1, h2]; omega⟩
  -- `x` free on the left (and not on the right): move `x` left.
  have s2 : (prob fun L : LinExt α => ((L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1) ∧
        ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1) ≤
      prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 2) ∧
        ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1 := by
    refine prob_le_of_swap_prev (E := fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1) fun L w hwx hadj hL => ?_
    obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hwx hadj
    have hyw : y ≠ w := fun e => by rw [e] at hL; omega
    exact ⟨by rw [h3 y hyw hyx, h2]; omega, w, hwx.symm, by rw [h1, h2]; omega⟩
  -- Promotion, then move `y` left.
  have s3 := prob_promote hxy hi
  have s4 : (prob fun L : LinExt α => ((L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1) ∧
        ∃ w, Incomp w y ∧ (L.1 y : ℕ) = L.1 w + 1) ≤
      prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + i ∧
        ¬ ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1 := by
    refine prob_le_of_swap_prev (E := fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 1) ∧
        ¬ ∃ u, Incomp u x ∧ (L.1 x : ℕ) = L.1 u + 1) fun L w hwy hadj hL => ?_
    obtain ⟨hL, hnp⟩ := hL
    obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hwy hadj
    have hxw : x ≠ w := fun e => by rw [e] at hL; omega
    have hx := h3 x hxw hxy.ne
    refine ⟨by rw [h2, hx]; omega, ?_⟩
    rintro ⟨u, hux, hu⟩
    have huw : u ≠ w := fun e => by rw [e, h1, hx] at hu; omega
    have huy : u ≠ y := fun e => by rw [e, h2, hx] at hu; omega
    rw [h3 u huw huy, hx] at hu
    exact hnp ⟨u, hux, hu⟩
  have hnn := prob_nonneg fun L : LinExt α => (L.1 y : ℕ) = L.1 x + (i + 2) ∧
    ¬ ∃ z, Incomp x z ∧ (L.1 z : ℕ) = L.1 x + 1
  linarith

end PosetSharedMiddle
