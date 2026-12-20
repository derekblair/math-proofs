import MathProofs.HasseJump.Selection

/-!
# Gluing two labelings along a bag

Two labelings `lam₁` and `lam₂` of regions `R₁`, `R₂` that meet only in a bag `B` and have the
same *level* on `B` (the same number of bag elements weakly below every bag element) can be
glued: there is a labeling `lam` of everything that orders `R₁` as `lam₁` does and `R₂` as
`lam₂` does (`exists_glue`). The construction is arithmetic: a value `v` is moved to
`M · lvl v + off v`, where `lvl v` counts the bag elements weakly below `v` and `off v` the
elements above the greatest bag value weakly below `v`, up to `v`; the side of `R₂` is shifted
by `N + 1` whenever its offset is positive, so that elements tied with a bag element stay tied.
-/

namespace HasseJump

open Finset

section Glue

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The greatest element of a set of numbers, or zero when it is empty. -/
def maxOr0 (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.max' h else 0

theorem maxOr0_le (s : Finset ℕ) {a : ℕ} (h : ∀ x ∈ s, x ≤ a) : maxOr0 s ≤ a := by
  unfold maxOr0
  split
  · exact Finset.max'_le _ ‹_› _ h
  · exact Nat.zero_le _

theorem maxOr0_lt_of_ne (s : Finset ℕ) {a : ℕ} (hle : ∀ x ∈ s, x ≤ a) (hne : maxOr0 s ≠ a) :
    maxOr0 s < a :=
  lt_of_le_of_ne (maxOr0_le s hle) hne

theorem maxOr0_mem (s : Finset ℕ) (h : s.Nonempty) : maxOr0 s ∈ s := by
  unfold maxOr0
  split
  · exact Finset.max'_mem _ ‹_›
  · exact absurd h ‹_›

theorem maxOr0_of_mem (s : Finset ℕ) {a : ℕ} (h : a ∈ s) (hle : ∀ x ∈ s, x ≤ a) : maxOr0 s = a := by
  refine le_antisymm (maxOr0_le s hle) ?_
  unfold maxOr0
  split
  · exact Finset.le_max' _ _ h
  · exact absurd (⟨a, h⟩ : s.Nonempty) ‹_›

theorem maxOr0_eq_zero (s : Finset ℕ) (h : s = ∅) : maxOr0 s = 0 := by
  unfold maxOr0
  rw [h]
  split
  · exact absurd ‹_› Finset.not_nonempty_empty
  · rfl

/-- The level of a value: the number of bag elements weakly below it. -/
def lvl (B : Finset V) (lam : V → ℕ) (v : ℕ) : ℕ := (B.filter fun y => lam y ≤ v).card

/-- The greatest bag value weakly below `v`, or `0` when there is none. -/
def base (B : Finset V) (lam : V → ℕ) (v : ℕ) : ℕ :=
  maxOr0 ((B.image lam).filter fun x => x ≤ v)

/-- The elements above the greatest bag value weakly below `v`, up to `v` itself. -/
def offs (B : Finset V) (lam : V → ℕ) (v : ℕ) : Finset V :=
  univ.filter fun z => base B lam v < lam z ∧ lam z ≤ v

/-- The offset of a value: the number of such elements. -/
def off (B : Finset V) (lam : V → ℕ) (v : ℕ) : ℕ := (offs B lam v).card
omit [DecidableEq V] [Fintype V] in

theorem lvl_mono (B : Finset V) (lam : V → ℕ) {v v' : ℕ} (h : v ≤ v') : lvl B lam v ≤ lvl B lam v' :=
  Finset.card_le_card (Finset.subset_iff.2 fun _y hy => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1,
    le_trans (Finset.mem_filter.1 hy).2 h⟩)
omit [DecidableEq V] [Fintype V] in

theorem lvl_le_card (B : Finset V) (lam : V → ℕ) (v : ℕ) : lvl B lam v ≤ B.card :=
  Finset.card_filter_le _ _
omit [DecidableEq V] in

theorem off_le (B : Finset V) (lam : V → ℕ) (v : ℕ) : off B lam v ≤ Fintype.card V := by
  unfold off
  calc (offs B lam v).card ≤ univ.card := Finset.card_filter_le _ _
    _ = Fintype.card V := Finset.card_univ

omit [DecidableEq V] [Fintype V] in
/-- The bag elements weakly below the smaller value are strictly fewer when the larger value
is attained: the element attesting it is one more. -/
theorem lvl_lt_of_lt (B : Finset V) (lam : V → ℕ) {v v' : ℕ} (h : v < v') (hz : ∃ z ∈ B, lam z = v') :
    lvl B lam v < lvl B lam v' := by
  obtain ⟨z, hzB, hz⟩ := hz
  rw [lvl, lvl]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun he => ?_⟩)
  · exact Finset.subset_iff.2 fun y hy => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1,
      le_trans (Finset.mem_filter.1 hy).2 h.le⟩
  · have hzt : z ∈ B.filter fun y => lam y ≤ v' := Finset.mem_filter.2 ⟨hzB, hz ▸ le_rfl⟩
    have hzs : z ∉ B.filter fun y => lam y ≤ v := fun hn => by
      have := (Finset.mem_filter.1 hn).2
      omega
    exact hzs (by rw [he]; exact hzt)

omit [DecidableEq V] [Fintype V] in
/-- With equal levels, the bag elements weakly below are the same. -/
theorem filter_eq_of_lvl_eq (B : Finset V) (lam : V → ℕ) {v v' : ℕ} (h : v ≤ v')
    (hl : lvl B lam v = lvl B lam v') :
    B.filter fun y => lam y ≤ v = B.filter fun y => lam y ≤ v' := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_iff.2 fun y hy => Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hy).1, le_trans (Finset.mem_filter.1 hy).2 h⟩) ?_
  rw [lvl, lvl] at hl
  omega
omit [DecidableEq V] [Fintype V] in

theorem base_eq_of_lvl_eq (B : Finset V) (lam : V → ℕ) {v v' : ℕ} (h : v ≤ v')
    (hl : lvl B lam v = lvl B lam v') : base B lam v = base B lam v' := by
  unfold base
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hyB, rfl⟩, hx⟩
    have : y ∈ B.filter fun y => lam y ≤ v := Finset.mem_filter.2 ⟨hyB, hx⟩
    rw [filter_eq_of_lvl_eq B lam h hl] at this
    exact ⟨⟨y, (Finset.mem_filter.1 this).1, rfl⟩, (Finset.mem_filter.1 this).2⟩
  · rintro ⟨⟨y, hyB, rfl⟩, hx⟩
    have : y ∈ B.filter fun y => lam y ≤ v' := Finset.mem_filter.2 ⟨hyB, hx⟩
    rw [← filter_eq_of_lvl_eq B lam h hl] at this
    exact ⟨⟨y, (Finset.mem_filter.1 this).1, rfl⟩, (Finset.mem_filter.1 this).2⟩

omit [DecidableEq V] [Fintype V] in
/-- The base of the larger of two values with equal levels is below it: a bag element at that
value would make the level larger. -/
theorem base_lt (B : Finset V) (lam : V → ℕ) {v v' : ℕ} (h : v < v') (hz : ∃ z, lam z = v')
    (hl : lvl B lam v = lvl B lam v') : base B lam v' < v' := by
  obtain ⟨z, hz⟩ := hz
  have heq := filter_eq_of_lvl_eq B lam h.le hl
  have hle : ∀ x ∈ (B.image lam).filter (fun x => x ≤ v'), x ≤ v' := fun x hx => (Finset.mem_filter.1 hx).2
  by_cases hne : ((B.image lam).filter (fun x => x ≤ v')).Nonempty
  · refine maxOr0_lt_of_ne _ hle ?_
    intro hmax
    have h1 : maxOr0 ((B.image lam).filter (fun x => x ≤ v')) ∈
        (B.image lam).filter (fun x => x ≤ v') := maxOr0_mem _ hne
    rw [hmax] at h1
    have hmem : v' ∈ (B.image lam).filter (fun x => x ≤ v') := h1
    obtain ⟨y, hyB, hyv⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hmem).1
    have hy' : y ∈ B.filter fun y => lam y ≤ v' := Finset.mem_filter.2 ⟨hyB, le_of_eq hyv⟩
    rw [← heq] at hy'
    have := (Finset.mem_filter.1 hy').2
    rw [hyv] at this
    omega
  · unfold base
    rw [maxOr0_eq_zero _ (Finset.not_nonempty_iff_eq_empty.1 hne)]
    omega

omit [DecidableEq V] in
/-- With equal levels and the larger value attained, the offset strictly increases. -/
theorem off_lt_of_lt (B : Finset V) (lam : V → ℕ) {v v' : ℕ} (h : v < v') (hz : ∃ z, lam z = v')
    (hl : lvl B lam v = lvl B lam v') : off B lam v < off B lam v' := by
  obtain ⟨z, hz⟩ := hz
  have hbase : base B lam v = base B lam v' := base_eq_of_lvl_eq B lam h.le hl
  have hb := base_lt B lam h ⟨z, hz⟩ hl
  unfold off
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun he => ?_⟩)
  · intro w hw
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, by rw [← hbase]; exact h1,
      le_trans h2 h.le⟩
  · have hzt : z ∈ offs B lam v' :=
      Finset.mem_filter.2 ⟨mem_univ z, by rw [hz]; exact hb, by rw [hz]⟩
    have hzs : z ∈ offs B lam v := by rw [he]; exact hzt
    obtain ⟨-, -, h2⟩ := Finset.mem_filter.1 hzs
    rw [hz] at h2
    omega

omit [DecidableEq V] in
/-- The offset of a bag element is zero. -/
theorem off_eq_zero_of_mem (B : Finset V) (lam : V → ℕ) {x : V} (hx : x ∈ B) :
    off B lam (lam x) = 0 := by
  have hmem : lam x ∈ (B.image lam).filter (fun y => y ≤ lam x) :=
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, hx, rfl⟩, le_rfl⟩
  have hle : ∀ y ∈ (B.image lam).filter (fun y => y ≤ lam x), y ≤ lam x := fun y hy => (Finset.mem_filter.1 hy).2
  have hb : base B lam (lam x) = lam x := by
    unfold base
    exact maxOr0_of_mem _ hmem hle
  unfold off
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hz).2
  rw [hb] at h1
  omega

/-! ### The reparametrized labelings -/

/-- The transformation of the values of the first side. -/
def tr₁ (B : Finset V) (lam : V → ℕ) (M : ℕ) (v : ℕ) : ℕ := M * lvl B lam v + off B lam v

/-- The transformation of the values of the second side: shifted when the offset is positive. -/
def tr₂ (B : Finset V) (lam : V → ℕ) (M N : ℕ) (v : ℕ) : ℕ :=
  M * lvl B lam v + off B lam v + (if 0 < off B lam v then N + 1 else 0)

omit [DecidableEq V] in
theorem tr₁_strict (B : Finset V) (lam : V → ℕ) (M N : ℕ) (hN : Fintype.card V ≤ N) (hM : N < M)
    {v v' : ℕ} (h : v < v') (hz : ∃ z, lam z = v') : tr₁ B lam M v < tr₁ B lam M v' := by
  obtain ⟨z, hz⟩ := hz
  unfold tr₁
  have hoff : off B lam v ≤ N := le_trans (off_le B lam v) hN
  by_cases hl : lvl B lam v = lvl B lam v'
  · have ho := off_lt_of_lt B lam h ⟨z, hz⟩ hl
    rw [hl]
    omega
  · have hl' : lvl B lam v < lvl B lam v' := Nat.lt_of_le_of_ne (lvl_mono B lam h.le) hl
    have hm : M * lvl B lam v + M ≤ M * lvl B lam v' := by
      have : M * (lvl B lam v + 1) ≤ M * lvl B lam v' := by
        rw [mul_comm M (lvl B lam v + 1), mul_comm M (lvl B lam v')]
        exact mul_le_mul_left (by omega) M
      rw [mul_add, mul_one] at this
      omega
    have hm2 : M * lvl B lam v' ≤ M * lvl B lam v' + off B lam v' := Nat.le_add_right _ _
    omega

omit [DecidableEq V] in
theorem tr₂_strict (B : Finset V) (lam : V → ℕ) (M N : ℕ) (hN : Fintype.card V ≤ N) (hM : 2 * N + 1 < M)
    {v v' : ℕ} (h : v < v') (hz : ∃ z, lam z = v') : tr₂ B lam M N v < tr₂ B lam M N v' := by
  unfold tr₂
  have hoff : off B lam v ≤ N := le_trans (off_le B lam v) hN
  have hoff' : off B lam v' ≤ N := le_trans (off_le B lam v') hN
  by_cases hl : lvl B lam v = lvl B lam v'
  · obtain ⟨z, hz⟩ := hz
    have ho := off_lt_of_lt B lam h ⟨z, hz⟩ hl
    rw [hl]
    split <;> split <;> omega
  · have hl' : lvl B lam v < lvl B lam v' := Nat.lt_of_le_of_ne (lvl_mono B lam h.le) hl
    have hm : M * lvl B lam v + M ≤ M * lvl B lam v' := by
      have : M * (lvl B lam v + 1) ≤ M * lvl B lam v' := by
        rw [mul_comm M (lvl B lam v + 1), mul_comm M (lvl B lam v')]
        exact mul_le_mul_left (by omega) M
      rw [mul_add, mul_one] at this
      omega
    split <;> split <;> omega

/-! ### Gluing -/

/-- A transformation of the values that is strictly increasing on attained values preserves
and reflects the order, and the ties. -/
theorem le_iff_of_strict {X : Type*} {f : ℕ → ℕ} {lam : X → ℕ}
    (h : ∀ x y : X, lam x < lam y → f (lam x) < f (lam y)) (x y : X) :
    (f (lam x) ≤ f (lam y) ↔ lam x ≤ lam y) ∧ (f (lam x) = f (lam y) ↔ lam x = lam y) := by
  rcases lt_trichotomy (lam x) (lam y) with h1 | h1 | h1
  · have hlt := h x y h1
    exact ⟨⟨fun _ => h1.le, fun _ => hlt.le⟩, ⟨fun hc => by omega, fun hc => absurd hc (by omega)⟩⟩
  · rw [h1]
    exact ⟨⟨fun _ => le_rfl, fun _ => le_rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · have hlt := h y x h1
    exact ⟨⟨fun hc => by omega, fun hc => absurd hc (by omega)⟩,
      ⟨fun hc => by omega, fun hc => absurd hc (by omega)⟩⟩

/-- **Gluing along a bag.** -/
theorem exists_glue (B R₁ R₂ : Finset V) (lam₁ lam₂ : V → ℕ)
    (hB1 : B ⊆ R₁) (hB2 : B ⊆ R₂) (hcap : ∀ x ∈ R₁, x ∈ R₂ → x ∈ B)
    (hcode : ∀ x ∈ B, lvl B lam₁ (lam₁ x) = lvl B lam₂ (lam₂ x)) :
    ∃ lam : V → ℕ,
      (∀ x ∈ B, ∀ y ∈ B, (lam x ≤ lam y ↔ lam₁ x ≤ lam₁ y) ∧ (lam x ≤ lam y ↔ lam₂ x ≤ lam₂ y)) ∧
      (∀ x ∈ R₁, ∀ y ∈ R₁, (lam x ≤ lam y ↔ lam₁ x ≤ lam₁ y) ∧ (lam x = lam y ↔ lam₁ x = lam₁ y)) ∧
      (∀ x ∈ R₂, ∀ y ∈ R₂, (lam x ≤ lam y ↔ lam₂ x ≤ lam₂ y) ∧ (lam x = lam y ↔ lam₂ x = lam₂ y)) := by
  set N := Fintype.card V with hN
  set M := 2 * N + 3 with hM
  set lam : V → ℕ := fun x => if x ∈ B then tr₁ B lam₁ M (lam₁ x)
    else if x ∈ R₂ then tr₂ B lam₂ M N (lam₂ x) else tr₁ B lam₁ M (lam₁ x) with hlamdef
  have htr₁ : ∀ x ∈ R₁, lam x = tr₁ B lam₁ M (lam₁ x) := by
    intro x hx
    by_cases hxB : x ∈ B
    · simp only [hlamdef, hxB, ite_true]
    · have hx2 : x ∉ R₂ := fun h => hxB (hcap x hx h)
      simp only [hlamdef, hxB, ite_false, hx2, ite_false]
  have htr₂ : ∀ x ∈ R₂, lam x = tr₂ B lam₂ M N (lam₂ x) := by
    intro x hx
    by_cases hxB : x ∈ B
    · have h1 := off_eq_zero_of_mem B lam₁ hxB
      have h2 := off_eq_zero_of_mem B lam₂ hxB
      simp only [hlamdef, hxB, ite_true]
      unfold tr₁ tr₂
      rw [h1, h2, hcode x hxB]
      simp
    · simp only [hlamdef, hxB, ite_false, hx, ite_true]
  have hmono₁ : ∀ x ∈ R₁, ∀ y ∈ R₁, (lam x ≤ lam y ↔ lam₁ x ≤ lam₁ y) ∧
      (lam x = lam y ↔ lam₁ x = lam₁ y) := by
    intro x hx y hy
    rw [htr₁ x hx, htr₁ y hy]
    exact le_iff_of_strict (fun u w h => tr₁_strict B lam₁ M N le_rfl (by omega) h ⟨w, rfl⟩) x y
  have hmono₂ : ∀ x ∈ R₂, ∀ y ∈ R₂, (lam x ≤ lam y ↔ lam₂ x ≤ lam₂ y) ∧
      (lam x = lam y ↔ lam₂ x = lam₂ y) := by
    intro x hx y hy
    rw [htr₂ x hx, htr₂ y hy]
    exact le_iff_of_strict (fun u w h => tr₂_strict B lam₂ M N le_rfl (by omega) h ⟨w, rfl⟩) x y
  exact ⟨lam, fun x hx y hy => ⟨(hmono₁ x (hB1 hx) y (hB1 hy)).1, (hmono₂ x (hB2 hx) y (hB2 hy)).1⟩,
    hmono₁, hmono₂⟩

end Glue

end HasseJump
