import MathProofs.URMTreewidth.Boundary
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Maximum Spanning Forests for Max-Min Transitive Tables

Formalizes the sparse forest compression theorem for symmetric max-min transitive tables
(generalizing PR #145's `URMForest` to `WithBot α` for any linear order `α`):
1. `existsParents` and `closureIff`: every symmetric max-min transitive table on `Fin b`
   is completely determined by a parent forest `p : Fin b → Fin b` with `p i < i` for `i > 0`
   (at most `b - 1` edges).
2. `mmTable_val_eq_parent` and `card_mmTable_values_le`: every finite off-diagonal value in a
   symmetric max-min transitive table on `Fin b` appears on a parent-forest edge, so there are
   at most `b - 1` distinct finite values in the entire table.
3. `card_mmTable_le`: the number of symmetric, irreflexive, max-min transitive tables on
   `Fin b` with entries in `WithBot (Fin L)` is at most `(b * (L + 1)) ^ b = 2^{O(b log(b + L))}`.
4. `natExistsParents` and `natClosureIff`: direct `ℕ`-valued versions matching PR #145's
   `URMForest`.
-/

namespace URMTreewidth

open Finset Relation

section NatForest

/-- Sparse stored forest step on `ℕ`, matching PR #145's `URMForest.Step`. -/
def NatForestStep (m : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (w a b : ℕ) : Prop :=
  (0 < a ∧ p a = b ∨ 0 < b ∧ p b = a) ∧ w ≤ m a b

theorem natExistsParents (m : ℕ → ℕ → ℕ) :
    ∃ p : ℕ → ℕ, ∀ i, 0 < i →
      p i < i ∧ ∀ j, j < i → m i j ≤ m i (p i) := by
  classical
  have hp (i : ℕ) (hi : 0 < i) : ∃ j, j < i ∧ ∀ k, k < i → m i k ≤ m i j := by
    let V := (Finset.range i).image (m i)
    have hV : V.Nonempty := ⟨m i 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hi, rfl⟩⟩
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
    refine ⟨j, Finset.mem_range.mp hj, fun k hk => ?_⟩
    rw [he]
    exact Finset.le_max' V _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
  exact ⟨fun i => if hi : 0 < i then Classical.choose (hp i hi) else 0,
    fun i hi => by simpa [hi] using Classical.choose_spec (hp i hi)⟩

theorem natClosureIff (m : ℕ → ℕ → ℕ) (symm : ∀ i j, m i j = m j i)
    (trans : ∀ i j k w, w ≤ m i j → w ≤ m j k → w ≤ m i k)
    (p : ℕ → ℕ)
    (hp : ∀ i, 0 < i → p i < i ∧ ∀ j, j < i → m i j ≤ m i (p i))
    (w n a b : ℕ) (han : a < n) (hbn : b < n) :
    ReflTransGen (fun x y => x < n ∧ y < n ∧ NatForestStep m p w x y) a b ↔
      a = b ∨ w ≤ m a b := by
  let R := fun x y => x < n ∧ y < n ∧ NatForestStep m p w x y
  change ReflTransGen R a b ↔ _
  have hs {a b : ℕ} (h : R a b) : R b a :=
    ⟨h.2.1, h.1, h.2.2.1.symm, (symm a b) ▸ h.2.2.2⟩
  have reverse {a b : ℕ} (h : ReflTransGen R a b) : ReflTransGen R b a := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact (ReflTransGen.single (hs hstep)).trans ih
  have build (i : ℕ) : i < n → ∀ j, j < i → w ≤ m i j → ReflTransGen R i j := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hin j hj hw
      have hi : 0 < i := (Nat.zero_le j).trans_lt hj
      obtain ⟨hpi, hmax⟩ := hp i hi
      have hwp : w ≤ m i (p i) := hw.trans (hmax j hj)
      have first : ReflTransGen R i (p i) :=
        .single ⟨hin, hpi.trans hin, Or.inl ⟨hi, rfl⟩, hwp⟩
      have hop : w ≤ m (p i) j := trans _ _ _ _ ((symm i (p i)) ▸ hwp) hw
      rcases lt_trichotomy (p i) j with h | h | h
      · apply first.trans
        apply reverse
        apply ih j hj (hj.trans hin) (p i) h
        rwa [symm j (p i)]
      · exact h ▸ first
      · exact first.trans (ih (p i) hpi (hpi.trans hin) j h hop)
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      rcases ih hstep.1 with h | h
      · exact Or.inr (h ▸ hstep.2.2.2)
      · exact Or.inr (trans _ _ _ _ h hstep.2.2.2)
  · rintro (rfl | h)
    · exact .refl
    · rcases lt_trichotomy a b with hab | hab | hab
      · exact reverse (build b hbn a hab ((symm a b) ▸ h))
      · exact hab ▸ ReflTransGen.refl
      · exact build a han b hab h

end NatForest

section FinMMTable

variable {b : ℕ} {α : Type*} [LinearOrder α]

/-- A symmetric, irreflexive (`⊥`-diagonal), max-min transitive table on `Fin b`. -/
structure IsMMTable (m : Fin b → Fin b → WithBot α) : Prop where
  diag : ∀ i, m i i = ⊥
  symm : ∀ i j, m i j = m j i
  trans : ∀ i j k, i ≠ k → min (m i j) (m j k) ≤ m i k

/-- Undirected parent-forest step at threshold `w : α` on `Fin b`. -/
def ForestStep (m : Fin b → Fin b → WithBot α) (p : Fin b → Fin b)
    (w : α) (a c : Fin b) : Prop :=
  ((0 < a.val ∧ p a = c) ∨ (0 < c.val ∧ p c = a)) ∧ (w : WithBot α) ≤ m a c

/-- Every table `m : Fin b → Fin b → WithBot α` has a parent map `p : Fin b → Fin b`
picking for each `i > 0` an earlier vertex `p i < i` maximizing `m i j` over `j < i`. -/
theorem exists_parent_forest (m : Fin b → Fin b → WithBot α) :
    ∃ p : Fin b → Fin b, ∀ i : Fin b, 0 < i.val →
      p i < i ∧ ∀ j : Fin b, j < i → m i j ≤ m i (p i) := by
  classical
  have hp (i : Fin b) (hi : 0 < i.val) :
      ∃ j : Fin b, j < i ∧ ∀ k : Fin b, k < i → m i k ≤ m i j := by
    let earlier : Finset (Fin b) := Finset.univ.filter (· < i)
    have hne : earlier.Nonempty := ⟨⟨0, lt_trans hi i.isLt⟩, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    obtain ⟨j, hj, hmax⟩ := exists_max_image earlier (m i) hne
    exact ⟨j, (mem_filter.1 hj).2, fun k hk => hmax k (mem_filter.2 ⟨mem_univ _, hk⟩)⟩
  refine ⟨fun i => if hi : 0 < i.val then Classical.choose (hp i hi) else i, fun i hi => ?_⟩
  simpa [hi] using Classical.choose_spec (hp i hi)

/-- **Sparse Forest Closure Theorem**: on `Fin b`, threshold-`w` reachability in a parent
forest of a symmetric max-min transitive table `m` coincides with `a = b ∨ ↑w ≤ m a b`. -/
theorem forest_closure_iff {m : Fin b → Fin b → WithBot α} (hm : IsMMTable m)
    {p : Fin b → Fin b}
    (hp : ∀ i : Fin b, 0 < i.val → p i < i ∧ ∀ j : Fin b, j < i → m i j ≤ m i (p i))
    (w : α) (a c : Fin b) :
    ReflTransGen (ForestStep m p w) a c ↔ a = c ∨ (w : WithBot α) ≤ m a c := by
  have hsymm : ∀ {x y : Fin b}, ForestStep m p w x y → ForestStep m p w y x :=
    fun {x y} h => ⟨h.1.symm, (hm.symm x y) ▸ h.2⟩
  have hrev : ∀ {x y : Fin b},
      ReflTransGen (ForestStep m p w) x y → ReflTransGen (ForestStep m p w) y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact (ReflTransGen.single (hsymm hs)).trans ih
  have htrans : ∀ x y z : Fin b, x ≠ z →
      (w : WithBot α) ≤ m x y → (w : WithBot α) ≤ m y z → (w : WithBot α) ≤ m x z :=
    fun x y z hxz h1 h2 => (le_min h1 h2).trans (hm.trans x y z hxz)
  have hbuild : ∀ (n : ℕ) (i : Fin b), i.val = n →
      ∀ j : Fin b, j < i → (w : WithBot α) ≤ m i j → ReflTransGen (ForestStep m p w) i j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi_eq j hj hw
      have hi : 0 < i.val := (Nat.zero_le j.val).trans_lt hj
      obtain ⟨hpi, hmax⟩ := hp i hi
      have hwp : (w : WithBot α) ≤ m i (p i) := hw.trans (hmax j hj)
      have first : ReflTransGen (ForestStep m p w) i (p i) :=
        .single ⟨Or.inl ⟨hi, rfl⟩, hwp⟩
      rcases lt_trichotomy (p i) j with h | h | h
      · have hop : (w : WithBot α) ≤ m j (p i) :=
          htrans j i (p i) (ne_of_gt h) ((hm.symm i j) ▸ hw) hwp
        exact first.trans (hrev (ih j.val (hi_eq ▸ hj) j rfl (p i) h hop))
      · exact h ▸ first
      · have hop : (w : WithBot α) ≤ m (p i) j :=
          htrans (p i) i j (ne_of_gt h) ((hm.symm i (p i)) ▸ hwp) hw
        exact first.trans (ih (p i).val (hi_eq ▸ hpi) (p i) rfl j h hop)
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy ih =>
      rcases ih with rfl | hax
      · exact Or.inr hxy.2
      · by_cases hay : a = y
        · exact Or.inl hay
        · exact Or.inr (htrans a x y hay hax hxy.2)
  · rintro (rfl | h)
    · exact .refl
    · rcases lt_trichotomy a c with hac | hac | hac
      · exact hrev (hbuild c.val c rfl a hac ((hm.symm a c) ▸ h))
      · exact hac ▸ .refl
      · exact hbuild a.val a rfl c hac h

/-- Every finite entry `m a c = ↑w` of a symmetric max-min transitive table equals the weight
of some parent-forest edge `m k (p k)` (`0 < k.val`). -/
theorem mmTable_val_eq_parent {m : Fin b → Fin b → WithBot α} (hm : IsMMTable m)
    {p : Fin b → Fin b}
    (hp : ∀ i : Fin b, 0 < i.val → p i < i ∧ ∀ j : Fin b, j < i → m i j ≤ m i (p i))
    {a c : Fin b} {w : α} (hw : m a c = ↑w) :
    ∃ k : Fin b, 0 < k.val ∧ m k (p k) = ↑w := by
  have hac : a ≠ c := by
    intro h; subst h; rw [hm.diag] at hw; cases hw
  have hreach : ReflTransGen (ForestStep m p w) a c :=
    (forest_closure_iff hm hp w a c).2 (Or.inr (le_of_eq hw.symm))
  have hstep_lemma : ∀ {x y : Fin b}, ReflTransGen (ForestStep m p w) x y →
      (∃ k : Fin b, 0 < k.val ∧ m k (p k) = ↑w) ∨
      x = y ∨
      ∃ w' : α, w < w' ∧ ReflTransGen (ForestStep m p w') x y := by
    intro x y hr
    induction hr with
    | refl => exact Or.inr (Or.inl rfl)
    | @tail u v _ huv ih =>
      rcases ih with hex | rfl | ⟨w₁, hw₁, hr₁⟩
      · exact Or.inl hex
      · -- Single step `x → v` at threshold `w`.
        rcases lt_or_eq_of_le huv.2 with hlt | heq
        · cases hmv : m x v with
          | bot => rw [hmv] at hlt; exact False.elim (not_lt_bot hlt)
          | coe w₂ =>
            rw [hmv] at hlt
            refine Or.inr (Or.inr ⟨w₂, WithBot.coe_lt_coe.1 hlt, .single ⟨huv.1, ?_⟩⟩)
            rw [hmv]
        · rcases huv.1 with ⟨hu0, hpu⟩ | ⟨hv0, hpv⟩
          · exact Or.inl ⟨x, hu0, hpu.symm ▸ heq.symm⟩
          · exact Or.inl ⟨v, hv0, by rw [hpv, hm.symm]; exact heq.symm⟩
      · rcases lt_or_eq_of_le huv.2 with hlt | heq
        · cases hmv : m u v with
          | bot => rw [hmv] at hlt; exact False.elim (not_lt_bot hlt)
          | coe w₂ =>
            rw [hmv] at hlt
            have hw₂ : w < w₂ := WithBot.coe_lt_coe.1 hlt
            let w' := min w₁ w₂
            have hww' : w < w' := lt_min hw₁ hw₂
            have hr₁' : ReflTransGen (ForestStep m p w') x u :=
              ReflTransGen.mono
                (fun s t hs => ⟨hs.1, (WithBot.coe_le_coe.2 (min_le_left w₁ w₂)).trans hs.2⟩)
                _ _ hr₁
            have huv' : ForestStep m p w' u v :=
              ⟨huv.1, by rw [hmv]; exact WithBot.coe_le_coe.2 (min_le_right w₁ w₂)⟩
            exact Or.inr (Or.inr ⟨w', hww', hr₁'.tail huv'⟩)
        · rcases huv.1 with ⟨hu0, hpu⟩ | ⟨hv0, hpv⟩
          · exact Or.inl ⟨u, hu0, hpu.symm ▸ heq.symm⟩
          · exact Or.inl ⟨v, hv0, by rw [hpv, hm.symm]; exact heq.symm⟩
  rcases hstep_lemma hreach with hex | heq | ⟨w', hww', hr'⟩
  · exact hex
  · exact False.elim (hac heq)
  · rcases (forest_closure_iff hm hp w' a c).1 hr' with heq | hle
    · exact False.elim (hac heq)
    · rw [hw] at hle
      exact False.elim (not_le_of_gt hww' (WithBot.coe_le_coe.1 hle))

/-- The finite set of all finite values occurring in a table `m : Fin b → Fin b → WithBot α`. -/
def tableFinVals [DecidableEq α] (m : Fin b → Fin b → WithBot α) : Finset α :=
  (Finset.univ.product Finset.univ).biUnion fun p =>
    match m p.1 p.2 with
    | ⊥ => ∅
    | (w : α) => {w}

omit [LinearOrder α] in
theorem mem_tableFinVals [DecidableEq α] {m : Fin b → Fin b → WithBot α} {w : α} :
    w ∈ tableFinVals m ↔ ∃ i j : Fin b, m i j = ↑w := by
  simp only [tableFinVals, mem_biUnion, Prod.exists]
  constructor
  · rintro ⟨i, j, _, hw⟩
    cases h : m i j with
    | bot => rw [h] at hw; simp at hw
    | coe x =>
      rw [h] at hw
      simp only [mem_singleton] at hw
      exact ⟨i, j, hw ▸ h⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨i, j, mem_product.2 ⟨mem_univ _, mem_univ _⟩, by rw [hij]; simp⟩

/-- **Distinct-Value Bound (`≤ b - 1`)**: every symmetric max-min transitive table on `Fin b`
takes at most `b - 1` distinct finite values. -/
theorem card_tableFinVals_le [DecidableEq α] {m : Fin b → Fin b → WithBot α}
    (hm : IsMMTable m) : (tableFinVals m).card ≤ b - 1 := by
  classical
  obtain ⟨p, hp⟩ := exists_parent_forest m
  let posIdx : Finset (Fin b) := Finset.univ.filter (fun k : Fin b => 0 < k.val)
  let parentVals : Finset α := posIdx.biUnion fun k =>
    match m k (p k) with
    | ⊥ => ∅
    | (w : α) => {w}
  have hsub : tableFinVals m ⊆ parentVals := by
    intro w hw
    obtain ⟨i, j, hij⟩ := mem_tableFinVals.1 hw
    obtain ⟨k, hk0, hkp⟩ := mmTable_val_eq_parent hm hp hij
    exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, hk0⟩, by rw [hkp]; simp⟩
  have hcard1 : parentVals.card ≤ posIdx.card := by
    refine (card_biUnion_le).trans ?_
    calc ∑ k ∈ posIdx, (match m k (p k) with | ⊥ => (∅ : Finset α) | (w : α) => {w}).card
        ≤ ∑ _k ∈ posIdx, 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          cases m k (p k) <;> simp
      _ = posIdx.card := by simp
  have hcard2 : posIdx.card ≤ b - 1 := by
    cases b with
    | zero => simp [posIdx]
    | succ n =>
      have hzero : (0 : Fin (n + 1)) ∉ posIdx := by simp [posIdx]
      have hsub' : posIdx ⊆ Finset.univ.erase (0 : Fin (n + 1)) := by
        intro k hk
        exact mem_erase.2 ⟨fun h => hzero (h ▸ hk), mem_univ _⟩
      have := card_le_card hsub'
      simpa using this
  exact (card_le_card hsub).trans (hcard1.trans hcard2)

end FinMMTable

section MMTableCardinality

/-- Subtype of symmetric, irreflexive, max-min transitive tables on `Fin b` over `Fin L`. -/
abbrev MMTable (b L : ℕ) := { m : Fin b → Fin b → WithBot (Fin L) // IsMMTable m }

/-- Two `MMTable b L` values sharing a valid parent map and identical parent-edge weights are
equal. -/
theorem mmTable_eq_of_parent_eq {b L : ℕ} {m₁ m₂ : Fin b → Fin b → WithBot (Fin L)}
    (hm₁ : IsMMTable m₁) (hm₂ : IsMMTable m₂)
    {p : Fin b → Fin b}
    (hp₁ : ∀ i : Fin b, 0 < i.val → p i < i ∧ ∀ j : Fin b, j < i → m₁ i j ≤ m₁ i (p i))
    (hp₂ : ∀ i : Fin b, 0 < i.val → p i < i ∧ ∀ j : Fin b, j < i → m₂ i j ≤ m₂ i (p i))
    (heq : ∀ k : Fin b, 0 < k.val → m₁ k (p k) = m₂ k (p k)) :
    m₁ = m₂ := by
  have hstep : ∀ (w : Fin L) (x y : Fin b), ForestStep m₁ p w x y ↔ ForestStep m₂ p w x y := by
    intro w x y
    unfold ForestStep
    constructor
    · rintro ⟨hdir, hle⟩
      refine ⟨hdir, ?_⟩
      rcases hdir with ⟨hx0, rfl⟩ | ⟨hy0, rfl⟩
      · rwa [← heq x hx0]
      · rw [hm₂.symm, ← heq y hy0, hm₁.symm]; exact hle
    · rintro ⟨hdir, hle⟩
      refine ⟨hdir, ?_⟩
      rcases hdir with ⟨hx0, rfl⟩ | ⟨hy0, rfl⟩
      · rwa [heq x hx0]
      · rw [hm₁.symm, heq y hy0, hm₂.symm]; exact hle
  funext a c
  by_cases hac : a = c
  · subst hac; rw [hm₁.diag, hm₂.diag]
  have hiff : ∀ w : Fin L, (w : WithBot (Fin L)) ≤ m₁ a c ↔ (w : WithBot (Fin L)) ≤ m₂ a c := by
    intro w
    have h1 := forest_closure_iff hm₁ hp₁ w a c
    have h2 := forest_closure_iff hm₂ hp₂ w a c
    have heqR : ForestStep m₁ p w = ForestStep m₂ p w := by
      funext x y; exact propext (hstep w x y)
    rw [heqR] at h1
    have := h1.symm.trans h2
    simpa [hac] using this
  cases h1 : m₁ a c with
  | bot =>
    cases h2 : m₂ a c with
    | bot => rfl
    | coe w =>
      have := (hiff w).2 (le_of_eq h2.symm)
      rw [h1] at this
      exact False.elim (not_le_of_gt (WithBot.bot_lt_coe w) this)
  | coe w₁ =>
    cases h2 : m₂ a c with
    | bot =>
      have := (hiff w₁).1 (le_of_eq h1.symm)
      rw [h2] at this
      exact False.elim (not_le_of_gt (WithBot.bot_lt_coe w₁) this)
    | coe w₂ =>
      have hle1 : w₁ ≤ w₂ :=
        WithBot.coe_le_coe.1 (by rw [← h2]; exact (hiff w₁).1 (le_of_eq h1.symm))
      have hle2 : w₂ ≤ w₁ :=
        WithBot.coe_le_coe.1 (by rw [← h1]; exact (hiff w₂).2 (le_of_eq h2.symm))
      exact congrArg WithBot.some (le_antisymm hle1 hle2)

/-- **Sparse Forest State Count Bound**: the number of symmetric, irreflexive, max-min
transitive tables on `Fin b` with values in `WithBot (Fin L)` is at most
`(b * (L + 1)) ^ (b - 1)` (hence `≤ (b * (L + 1)) ^ b = 2^{O(b log(b + L))}`). -/
theorem card_mmTable_le (b L : ℕ) [Fintype (MMTable b L)] :
    Fintype.card (MMTable b L) ≤ (b * (L + 1)) ^ (b - 1) := by
  classical
  let PosIdx := { k : Fin b // 0 < k.val }
  let parentOf (m : MMTable b L) : Fin b → Fin b :=
    Classical.choose (exists_parent_forest m.1)
  have hparentOf (m : MMTable b L) :
      ∀ i : Fin b, 0 < i.val →
        parentOf m i < i ∧ ∀ j : Fin b, j < i → m.1 i j ≤ m.1 i (parentOf m i) :=
    Classical.choose_spec (exists_parent_forest m.1)
  let encode (m : MMTable b L) : PosIdx → Fin b × WithBot (Fin L) :=
    fun k => (parentOf m k.1, m.1 k.1 (parentOf m k.1))
  have hinj : Function.Injective encode := by
    intro m₁ m₂ heq
    apply Subtype.ext
    have hp_eq : ∀ k : Fin b, 0 < k.val → parentOf m₁ k = parentOf m₂ k := fun k hk =>
      congrArg Prod.fst (congrFun heq ⟨k, hk⟩)
    have hw_eq : ∀ k : Fin b, 0 < k.val → m₁.1 k (parentOf m₁ k) = m₂.1 k (parentOf m₁ k) := by
      intro k hk
      have h2 : m₁.1 k (parentOf m₁ k) = m₂.1 k (parentOf m₂ k) :=
        congrArg Prod.snd (congrFun heq ⟨k, hk⟩)
      rwa [← hp_eq k hk] at h2
    have hp₂' : ∀ i : Fin b, 0 < i.val →
        parentOf m₁ i < i ∧ ∀ j : Fin b, j < i → m₂.1 i j ≤ m₂.1 i (parentOf m₁ i) := by
      intro i hi
      rw [hp_eq i hi]
      exact hparentOf m₂ i hi
    exact mmTable_eq_of_parent_eq m₁.2 m₂.2 (hparentOf m₁) hp₂' hw_eq
  have hcard_le := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] at hcard_le
  have hwb : Fintype.card (WithBot (Fin L)) = L + 1 := by
    change Fintype.card (Option (Fin L)) = L + 1
    rw [Fintype.card_option, Fintype.card_fin]
  rw [hwb] at hcard_le
  have hpos_card : Fintype.card PosIdx = b - 1 := by
    cases b with
    | zero =>
      simp only [PosIdx, Nat.zero_sub]
      exact Fintype.card_eq_zero
    | succ n =>
      have hequiv : PosIdx ≃ Fin n :=
        { toFun := fun k => ⟨k.1.val - 1, by have := k.1.isLt; have := k.2; omega⟩
          invFun := fun j => ⟨⟨j.val + 1, by omega⟩, by simp⟩
          left_inv := fun k => by ext; have := k.2; dsimp; omega
          right_inv := fun j => by ext; simp }
      rw [Fintype.card_congr hequiv, Fintype.card_fin]
      omega
  rwa [hpos_card] at hcard_le

theorem card_mmTable_le_pow (b L : ℕ) [Fintype (MMTable b L)] :
    Fintype.card (MMTable b L) ≤ ((b + 1) * (L + 1)) ^ b := by
  calc Fintype.card (MMTable b L)
      ≤ (b * (L + 1)) ^ (b - 1) := card_mmTable_le b L
    _ ≤ ((b + 1) * (L + 1)) ^ (b - 1) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ b)) _
    _ ≤ ((b + 1) * (L + 1)) ^ b :=
        Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos L)) (Nat.sub_le b 1)

end MMTableCardinality

end URMTreewidth
