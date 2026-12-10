import TwoPairs.LinExt
import TwoPairs.Model

/-!
# The gap encoding (Lemmas 2.1 and 2.2)

Let `α` be a finite poset and `Q = ![b₁, b₂, c₁, c₂]` with `Config Q`: `b₁ < b₂`, `c₁ < c₂`, every
`bᵢ` incomparable with every `cⱼ`, and the remaining elements `A = chainA Q` pairwise comparable.

* The profile `l q = #{a ∈ A | a < q}`, `u q = |A| - #{a ∈ A | q < a}` satisfies `ProfileOK`
  (`profileOK_of_config`, Lemma 2.1).
* A linear extension `f` is encoded by `toExt f = (κ, K, g)`: `κ`, `K` count the `c`'s before
  `b₁`, `b₂`, and `g q` is the number of chain elements before `q`.  This is a bijection from the
  linear extensions onto the gap model `X l u` (Lemma 2.2).  Its inverse ranks `α` by the keys
  `8 g_q + pos_q` on `Q` and `8 rk a + 4` on the chain (`keyOf`), where `pos_q` is the rank of `q`
  within `Q` and `rk a = #{a' ∈ A | a' < a}` is the rank of `a` in the chain.
* Under the encoding, `bᵢ ≺ cⱼ` and `q ≺ a` become the events counted by `HasBal`
  (`event_cross`, `event_chain`), so `Pr` of each pair is a quotient of gap-model counts
  (`card_event`, `card_linExt`).

The chain elements are not enumerated: a chain element is identified by its rank `rk a = lo Q a`,
and a down-closed set of chain elements is the initial segment of its size (`mem_downset_iff`).
-/

namespace TwoPairs

open Finset

/-! ### Ranks within `Q` -/

/-- The rank of each element of `Q` within `Q` in the interleaving `(κ, K)`:
`b₁ ↦ κ`, `b₂ ↦ K + 1`, `c₁ ↦ #{b's before c₁}`, `c₂ ↦ 1 + #{b's before c₂}`. -/
def posQ (κ K : ℕ) : Fin 4 → ℕ := ![κ, K + 1, below2 κ K 1, 1 + below2 κ K 2]

theorem below2_le (a b j : ℕ) : below2 a b j ≤ 2 := by
  unfold below2; split <;> split <;> omega

theorem posQ_le (κ K : ℕ) (hκ : κ ≤ 2) (hK : K ≤ 2) (i : Fin 4) : posQ κ K i ≤ 3 := by
  have := below2_le κ K 1; have := below2_le κ K 2
  fin_cases i <;>
    simp only [posQ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v4_0, v4_1, v4_2, v4_3] <;> omega

theorem posQ_inj {κ K : ℕ} (h : κ ≤ K) {i j : Fin 4} (hij : posQ κ K i = posQ κ K j) :
    i = j := by
  have e1 := below2_cases κ K 1 h; have e2 := below2_cases κ K 2 h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       simp only [posQ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v4_0, v4_1, v4_2, v4_3]
         at hij
       omega)

/-- `posQ` is the rank within `Q`: for positions `p` with `p₀ < p₁`, `p₂ < p₃`, it is strictly
monotone in `p` when `κ`, `K` count the `c`'s before `b₁`, `b₂`. -/
theorem posQ_lt_of_lt {p : Fin 4 → ℕ} (h01 : p 0 < p 1) (h23 : p 2 < p 3) {i j : Fin 4}
    (h : p i < p j) :
    posQ (below2 (p 2) (p 3) (p 0)) (below2 (p 2) (p 3) (p 1)) i <
      posQ (below2 (p 2) (p 3) (p 0)) (below2 (p 2) (p 3) (p 1)) j := by
  have k0 := below2_cases (p 2) (p 3) (p 0) h23.le
  have k1 := below2_cases (p 2) (p 3) (p 1) h23.le
  have hle : below2 (p 2) (p 3) (p 0) ≤ below2 (p 2) (p 3) (p 1) := by omega
  have e1 := below2_cases _ _ 1 hle
  have e2 := below2_cases _ _ 2 hle
  fin_cases i <;> fin_cases j <;>
    simp only [posQ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v4_0, v4_1, v4_2, v4_3]
      at h ⊢ <;> omega

/-- In a valid extension the keys `8 g_q + pos_q` of `Q` interleave as `(κ, K)` prescribes. -/
theorem below2_keys {κ K : ℕ} {g : Fin 4 → ℕ} (hv : Valid κ K g) :
    below2 (8 * g 2 + posQ κ K 2) (8 * g 3 + posQ κ K 3) (8 * g 0 + posQ κ K 0) = κ ∧
      below2 (8 * g 2 + posQ κ K 2) (8 * g 3 + posQ κ K 3) (8 * g 1 + posQ κ K 1) = K := by
  have hκK : κ ≤ K := by unfold Valid at hv; omega
  have e1 := below2_cases κ K 1 hκK
  have e2 := below2_cases κ K 2 hκK
  have hv' := (valid_iff κ K g).1 hv
  simp only [posQ, v4_0, v4_1, v4_2, v4_3]
  have k23 : 8 * g 2 + below2 κ K 1 ≤ 8 * g 3 + (1 + below2 κ K 2) := by omega
  have c0 := below2_cases _ _ (8 * g 0 + κ) k23
  have c1 := below2_cases _ _ (8 * g 1 + (K + 1)) k23
  omega

theorem below2_congr {a b j a' b' j' : ℕ} (ha : a < j ↔ a' < j') (hb : b < j ↔ b' < j') :
    below2 a b j = below2 a' b' j' := by
  simp only [below2, ha, hb]

/-! ### The configuration -/

section Config

variable {α : Type*} [PartialOrder α]

/-- The hypotheses of Theorem 1.1 for `Q = ![b₁, b₂, c₁, c₂]`: `b₁ < b₂`, `c₁ < c₂`, each `bᵢ`
incomparable with each `cⱼ`, and any two elements outside `Q` comparable. -/
structure Config (Q : Fin 4 → α) : Prop where
  lt01 : Q 0 < Q 1
  lt23 : Q 2 < Q 3
  inc : ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val → ¬ Q i ≤ Q j ∧ ¬ Q j ≤ Q i
  chain : ∀ x y : α, (∀ i, x ≠ Q i) → (∀ i, y ≠ Q i) → x ≤ y ∨ y ≤ x

variable {Q : Fin 4 → α}

theorem Config.ne (hC : Config Q) {i j : Fin 4} (h : i ≠ j) : Q i ≠ Q j := by
  have cross : ∀ a b : Fin 4, a.val < 2 → 2 ≤ b.val → Q a ≠ Q b := fun a b ha hb e =>
    (hC.inc a b ha hb).1 e.le
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl h
    | exact hC.lt01.ne
    | exact hC.lt01.ne'
    | exact hC.lt23.ne
    | exact hC.lt23.ne'
    | exact cross _ _ (by decide) (by decide)
    | exact (cross _ _ (by decide) (by decide)).symm

/-- The only strict relations inside `Q` are `b₁ < b₂` and `c₁ < c₂`. -/
theorem Config.lt_cases (hC : Config Q) {i j : Fin 4} (h : Q i < Q j) :
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) := by
  have cross : ∀ a b : Fin 4, a.val < 2 → 2 ≤ b.val → ¬ Q a < Q b ∧ ¬ Q b < Q a :=
    fun a b ha hb => ⟨fun h' => (hC.inc a b ha hb).1 h'.le, fun h' => (hC.inc a b ha hb).2 h'.le⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | decide
    | exact absurd h (lt_irrefl _)
    | exact absurd h (lt_asymm hC.lt01)
    | exact absurd h (lt_asymm hC.lt23)
    | exact absurd h (cross _ _ (by decide) (by decide)).1
    | exact absurd h (cross _ _ (by decide) (by decide)).2

end Config

/-! ### The chain and the profile -/

section ChainSet

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The chain `A`: the elements outside `Q`. -/
def chainA (Q : Fin 4 → α) : Finset α := univ.filter fun x => ∀ i, x ≠ Q i

theorem mem_chainA {Q : Fin 4 → α} {x : α} : x ∈ chainA Q ↔ ∀ i, x ≠ Q i := by
  simp only [chainA, mem_filter, mem_univ, true_and]

theorem elem_cases (Q : Fin 4 → α) (x : α) : (∃ i, x = Q i) ∨ x ∈ chainA Q := by
  by_cases h : ∃ i, x = Q i
  · exact Or.inl h
  · exact Or.inr (mem_chainA.2 fun i hi => h ⟨i, hi⟩)

end ChainSet

section Chain

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

theorem Config.trich {Q : Fin 4 → α} (hC : Config Q) {a b : α} (ha : a ∈ chainA Q)
    (hb : b ∈ chainA Q) : a < b ∨ a = b ∨ b < a := by
  rcases eq_or_ne a b with h | h
  · exact Or.inr (Or.inl h)
  · rcases hC.chain a b (mem_chainA.1 ha) (mem_chainA.1 hb) with h' | h'
    · exact Or.inl (lt_of_le_of_ne h' h)
    · exact Or.inr (Or.inr (lt_of_le_of_ne h' (Ne.symm h)))

/-- Disjoint events within a finset. -/
theorem card_filter_add_le {β : Type*} (s : Finset β) {P R : β → Prop} [DecidablePred P]
    [DecidablePred R] (h : ∀ a ∈ s, P a → ¬ R a) : #(s.filter P) + #(s.filter R) ≤ #s := by
  have h1 := card_filter_add_card_filter_not (s := s) P
  have h2 : #(s.filter R) ≤ #(s.filter fun a => ¬ P a) := card_le_card fun a ha => by
    simp only [mem_filter] at ha ⊢
    exact ⟨ha.1, fun hp => h a ha.1 hp ha.2⟩
  omega

variable [DecidableRel ((· < ·) : α → α → Prop)]

/-- The number of chain elements below `x`; for a chain element, its rank in the chain. -/
def lo (Q : Fin 4 → α) (x : α) : ℕ := #((chainA Q).filter (· < x))

/-- The number of chain elements above `x`. -/
def hi (Q : Fin 4 → α) (x : α) : ℕ := #((chainA Q).filter (x < ·))

/-- The profile: `l q` = number of chain elements below `q`. -/
def profL (Q : Fin 4 → α) (i : Fin 4) : ℕ := lo Q (Q i)

/-- The profile: `u q` = number of chain elements not above `q`. -/
def profU (Q : Fin 4 → α) (i : Fin 4) : ℕ := #(chainA Q) - hi Q (Q i)

variable {Q : Fin 4 → α}

theorem lo_lt_lo {a y : α} (ha : a ∈ chainA Q) (h : a < y) : lo Q a < lo Q y := by
  refine card_lt_card ((ssubset_iff_of_subset fun w hw => ?_).2 ⟨a, ?_, ?_⟩)
  · simp only [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans h⟩
  · simp only [mem_filter]; exact ⟨ha, h⟩
  · simp only [mem_filter, lt_irrefl, and_false, not_false_eq_true]

theorem lo_lt_card {a : α} (ha : a ∈ chainA Q) : lo Q a < #(chainA Q) :=
  card_lt_card (filter_ssubset.2 ⟨a, ha, lt_irrefl _⟩)

theorem lo_injOn (hC : Config Q) : Set.InjOn (lo Q) (chainA Q) := by
  intro a ha b hb h
  rcases hC.trich ha hb with h' | h' | h'
  · exact absurd h (lo_lt_lo ha h').ne
  · exact h'
  · exact absurd h (lo_lt_lo hb h').ne'

/-- `rk : A → [0, |A|)` is a bijection: every rank is attained. -/
theorem exists_lo_eq (hC : Config Q) {j : ℕ} (hj : j < #(chainA Q)) :
    ∃ a ∈ chainA Q, lo Q a = j := by
  have himg : (chainA Q).image (lo Q) = range #(chainA Q) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
      exact mem_range.2 (lo_lt_card ha)
    · rw [card_image_of_injOn (lo_injOn hC), card_range]
  have : j ∈ (chainA Q).image (lo Q) := by rw [himg]; exact mem_range.2 hj
  exact mem_image.1 this

/-- The initial segment of the chain of size `m`. -/
theorem card_lo_lt (hC : Config Q) {m : ℕ} (hm : m ≤ #(chainA Q)) :
    #((chainA Q).filter fun a => lo Q a < m) = m := by
  have h : ((chainA Q).filter fun a => lo Q a < m).image (lo Q) = range m := by
    ext i
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨a, ⟨-, hlt⟩, rfl⟩; exact hlt
    · intro hi
      obtain ⟨a, ha, rfl⟩ := exists_lo_eq hC (by omega : i < #(chainA Q))
      exact ⟨a, ⟨ha, hi⟩, rfl⟩
  rw [← card_image_of_injOn ((lo_injOn hC).mono (coe_subset.2 (filter_subset _ _))), h,
    card_range]

/-- A down-closed set of chain elements is the initial segment of its size. -/
theorem mem_downset_iff (hC : Config Q) {P : α → Prop} [DecidablePred P]
    (hP : ∀ a ∈ chainA Q, ∀ b ∈ chainA Q, P a → b < a → P b) {a : α} (ha : a ∈ chainA Q) :
    P a ↔ lo Q a < #((chainA Q).filter P) := by
  constructor
  · intro hPa
    have hsub : insert a ((chainA Q).filter (· < a)) ⊆ (chainA Q).filter P := by
      intro b hb
      rw [mem_insert, mem_filter] at hb
      rw [mem_filter]
      rcases hb with rfl | ⟨hb, hba⟩
      · exact ⟨ha, hPa⟩
      · exact ⟨hb, hP a ha b hb hPa hba⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp)] at this
    exact this
  · intro hlt
    by_contra hPa
    have hsub : (chainA Q).filter P ⊆ (chainA Q).filter (· < a) := by
      intro b hb
      rw [mem_filter] at hb ⊢
      refine ⟨hb.1, ?_⟩
      rcases hC.trich hb.1 ha with h | rfl | h
      · exact h
      · exact absurd hb.2 hPa
      · exact absurd (hP b hb.1 a ha hb.2 h) hPa
    exact absurd (card_le_card hsub) (not_le.2 hlt)

/-- A chain element above `x` has at least `|A| - hi x` chain elements below it. -/
theorem sub_hi_le_lo (hC : Config Q) {x a : α} (ha : a ∈ chainA Q) (h : x < a) :
    #(chainA Q) - hi Q x ≤ lo Q a := by
  have h1 := card_filter_add_card_filter_not (s := chainA Q) (· < a)
  have h2 : #((chainA Q).filter fun b => ¬ b < a) ≤ hi Q x := card_le_card fun b hb => by
    simp only [mem_filter] at hb ⊢
    refine ⟨hb.1, ?_⟩
    rcases hC.trich hb.1 ha with h' | rfl | h'
    · exact absurd h' hb.2
    · exact h
    · exact h.trans h'
  unfold lo; omega

/-- **Lemma 2.1.** The profile of the configuration satisfies the constraints `ProfileOK`. -/
theorem profileOK_of_config (hC : Config Q) : ProfileOK (profL Q) (profU Q) := by
  have dis : ∀ x y : α, (∀ a, ¬ (a < x ∧ y < a)) → lo Q x + hi Q y ≤ #(chainA Q) :=
    fun x y h => card_filter_add_le _ fun a _ h1 h2 => h a ⟨h1, h2⟩
  have hl : ∀ {x y : α}, x < y → lo Q x ≤ lo Q y := fun h => card_le_card fun a ha => by
    simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.trans h⟩
  have hh : ∀ {x y : α}, x < y → hi Q y ≤ hi Q x := fun h => card_le_card fun a ha => by
    simp only [mem_filter] at ha ⊢; exact ⟨ha.1, h.trans ha.2⟩
  refine ⟨fun i => ?_, hl hC.lt01, ?_, hl hC.lt23, ?_, ?_, ?_⟩
  · show lo Q (Q i) ≤ #(chainA Q) - hi Q (Q i)
    have := dis (Q i) (Q i) fun a h => lt_asymm h.1 h.2
    omega
  · show #(chainA Q) - hi Q (Q 0) ≤ #(chainA Q) - hi Q (Q 1)
    have := hh hC.lt01; omega
  · show #(chainA Q) - hi Q (Q 2) ≤ #(chainA Q) - hi Q (Q 3)
    have := hh hC.lt23; omega
  · show lo Q (Q 3) ≤ #(chainA Q) - hi Q (Q 0)
    have := dis (Q 3) (Q 0) fun a h =>
      (hC.inc 0 3 (by decide) (by decide)).1 (h.2.trans h.1).le
    omega
  · show lo Q (Q 1) ≤ #(chainA Q) - hi Q (Q 2)
    have := dis (Q 1) (Q 2) fun a h =>
      (hC.inc 1 2 (by decide) (by decide)).2 (h.2.trans h.1).le
    omega

end Chain

/-! ### From linear extensions to the gap model -/

section Encoding

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

/-- The gap of `x` in the linear extension `f`: the number of chain elements before `x`. -/
def gapOf (Q : Fin 4 → α) (f : α → Fin (Fintype.card α)) (x : α) : ℕ :=
  #((chainA Q).filter fun a => f a < f x)

/-- The gap encoding `(κ, K, g)` of a linear extension. -/
def toExt (Q : Fin 4 → α) (f : α → Fin (Fintype.card α)) : Ext :=
  (below2 (f (Q 2)) (f (Q 3)) (f (Q 0)), below2 (f (Q 2)) (f (Q 3)) (f (Q 1)),
    fun i => gapOf Q f (Q i))

omit [PartialOrder α] in
theorem gapOf_mono {Q : Fin 4 → α} {f : α → Fin (Fintype.card α)} {x y : α} (h : f x < f y) :
    gapOf Q f x ≤ gapOf Q f y := card_le_card fun a ha => by
  simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.trans h⟩

/-- The cross events `bᵢ ≺ cⱼ` in the gap model. -/
theorem event_cross {Q : Fin 4 → α} (hC : Config Q) {f : α → Fin (Fintype.card α)}
    (hf : f ∈ LinExt α) :
    (f (Q 0) < f (Q 2) ↔ (toExt Q f).1 = 0) ∧ (f (Q 0) < f (Q 3) ↔ (toExt Q f).1 ≤ 1) ∧
      (f (Q 1) < f (Q 2) ↔ (toExt Q f).2.1 = 0) ∧ (f (Q 1) < f (Q 3) ↔ (toExt Q f).2.1 ≤ 1) := by
  have hinj := (mem_linExt.1 hf).1.1
  have ne : ∀ i j : Fin 4, i ≠ j → (f (Q i) : ℕ) ≠ f (Q j) := fun i j h e =>
    hC.ne h (hinj (Fin.ext e))
  have h23 : (f (Q 2) : ℕ) < f (Q 3) := (mem_linExt.1 hf).2 hC.lt23
  have n02 := ne 0 2 (by decide); have n03 := ne 0 3 (by decide)
  have n12 := ne 1 2 (by decide); have n13 := ne 1 3 (by decide)
  have k0 := below2_cases (f (Q 2)) (f (Q 3)) (f (Q 0)) h23.le
  have k1 := below2_cases (f (Q 2)) (f (Q 3)) (f (Q 1)) h23.le
  simp only [toExt, Fin.lt_def]
  omega

variable [DecidableRel ((· < ·) : α → α → Prop)]

/-- The key of `z` in the gap-model extension `x`: `8 g_q + pos_q` on `Q`, `8 rk a + 4` on the
chain. -/
def keyOf (Q : Fin 4 → α) (x : Ext) (z : α) : ℕ :=
  if z = Q 0 then 8 * x.2.2 0 + posQ x.1 x.2.1 0
  else if z = Q 1 then 8 * x.2.2 1 + posQ x.1 x.2.1 1
  else if z = Q 2 then 8 * x.2.2 2 + posQ x.1 x.2.1 2
  else if z = Q 3 then 8 * x.2.2 3 + posQ x.1 x.2.1 3
  else 8 * lo Q z + 4

variable {Q : Fin 4 → α}

/-- In a linear extension, the chain elements before `x` form an initial segment. -/
theorem lt_iff_lo_lt_gap (hC : Config Q) {f : α → Fin (Fintype.card α)} (hf : f ∈ LinExt α)
    {a : α} (ha : a ∈ chainA Q) (x : α) : f a < f x ↔ lo Q a < gapOf Q f x :=
  mem_downset_iff hC (fun _ _ _ _ h hba => ((mem_linExt.1 hf).2 hba).trans h) ha

theorem keyOf_Q (hC : Config Q) {x : Ext} (i : Fin 4) :
    keyOf Q x (Q i) = 8 * x.2.2 i + posQ x.1 x.2.1 i := by
  have n10 : Q 1 ≠ Q 0 := hC.ne (by decide)
  have n20 : Q 2 ≠ Q 0 := hC.ne (by decide)
  have n21 : Q 2 ≠ Q 1 := hC.ne (by decide)
  have n30 : Q 3 ≠ Q 0 := hC.ne (by decide)
  have n31 : Q 3 ≠ Q 1 := hC.ne (by decide)
  have n32 : Q 3 ≠ Q 2 := hC.ne (by decide)
  have e0 : keyOf Q x (Q 0) = 8 * x.2.2 0 + posQ x.1 x.2.1 0 := ite_eq_left rfl
  have e1 : keyOf Q x (Q 1) = 8 * x.2.2 1 + posQ x.1 x.2.1 1 := by
    rw [keyOf, ite_eq_right n10, ite_eq_left rfl]
  have e2 : keyOf Q x (Q 2) = 8 * x.2.2 2 + posQ x.1 x.2.1 2 := by
    rw [keyOf, ite_eq_right n20, ite_eq_right n21, ite_eq_left rfl]
  have e3 : keyOf Q x (Q 3) = 8 * x.2.2 3 + posQ x.1 x.2.1 3 := by
    rw [keyOf, ite_eq_right n30, ite_eq_right n31, ite_eq_right n32, ite_eq_left rfl]
  fin_cases i
  exacts [e0, e1, e2, e3]

theorem keyOf_A {x : Ext} {z : α} (hz : z ∈ chainA Q) : keyOf Q x z = 8 * lo Q z + 4 := by
  rw [mem_chainA] at hz
  rw [keyOf, ite_eq_right (hz 0), ite_eq_right (hz 1), ite_eq_right (hz 2), ite_eq_right (hz 3)]

/-- The encoding lands in the gap model (Lemma 2.2, first half). -/
theorem toExt_mem (hC : Config Q) {f : α → Fin (Fintype.card α)} (hf : f ∈ LinExt α) :
    toExt Q f ∈ X (profL Q) (profU Q) := by
  have hinj := (mem_linExt.1 hf).1.1
  have hmono := (mem_linExt.1 hf).2
  have ne : ∀ i j : Fin 4, i ≠ j → (f (Q i) : ℕ) ≠ f (Q j) := fun i j h e =>
    hC.ne h (hinj (Fin.ext e))
  have gm : ∀ i j : Fin 4, (f (Q i) : ℕ) < f (Q j) → gapOf Q f (Q i) ≤ gapOf Q f (Q j) :=
    fun i j h => gapOf_mono (Fin.lt_def.2 h)
  have h01 : (f (Q 0) : ℕ) < f (Q 1) := hmono hC.lt01
  have h23 : (f (Q 2) : ℕ) < f (Q 3) := hmono hC.lt23
  have n02 := ne 0 2 (by decide); have n03 := ne 0 3 (by decide)
  have n12 := ne 1 2 (by decide); have n13 := ne 1 3 (by decide)
  have k0 := below2_cases (f (Q 2)) (f (Q 3)) (f (Q 0)) h23.le
  have k1 := below2_cases (f (Q 2)) (f (Q 3)) (f (Q 1)) h23.le
  have g01 := gm 0 1; have g23 := gm 2 3; have g02 := gm 0 2; have g20 := gm 2 0
  have g03 := gm 0 3; have g30 := gm 3 0; have g12 := gm 1 2; have g21 := gm 2 1
  have g13 := gm 1 3; have g31 := gm 3 1
  rw [mem_X]
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · -- `a < q` forces `a` before `q`
    exact card_le_card fun a ha => by
      simp only [mem_filter] at ha ⊢; exact ⟨ha.1, hmono ha.2⟩
  · -- the chain elements before `q` and those above `q` are disjoint
    have := card_filter_add_le (chainA Q) (P := fun a => f a < f (Q i)) (R := (Q i < ·))
      fun a _ h1 h2 => lt_asymm h1 (hmono h2)
    show gapOf Q f (Q i) ≤ #(chainA Q) - hi Q (Q i)
    unfold gapOf hi; omega
  · unfold Valid
    simp only [toExt]
    omega

/-- Under the encoding, the keys order `α` exactly as the linear extension does. -/
theorem keyOf_toExt_lt (hC : Config Q) {f : α → Fin (Fintype.card α)} (hf : f ∈ LinExt α)
    {z y : α} (h : f z < f y) : keyOf Q (toExt Q f) z < keyOf Q (toExt Q f) y := by
  have hinj := (mem_linExt.1 hf).1.1
  have hmono := (mem_linExt.1 hf).2
  have hp := posQ_le (toExt Q f).1 (toExt Q f).2.1 (below2_le _ _ _) (below2_le _ _ _)
  rcases elem_cases Q z with ⟨i, rfl⟩ | hz <;> rcases elem_cases Q y with ⟨j, rfl⟩ | hy
  · rw [keyOf_Q hC, keyOf_Q hC]
    have hg : gapOf Q f (Q i) ≤ gapOf Q f (Q j) := gapOf_mono h
    have := posQ_lt_of_lt (p := fun i => (f (Q i) : ℕ)) (hmono hC.lt01) (hmono hC.lt23)
      (i := i) (j := j) (Fin.lt_def.1 h)
    simp only [toExt]
    omega
  · rw [keyOf_Q hC, keyOf_A hy]
    have h1 : ¬ lo Q y < gapOf Q f (Q i) := fun hlt =>
      lt_asymm h ((lt_iff_lo_lt_gap hC hf hy (Q i)).2 hlt)
    have := hp i
    simp only [toExt] at this ⊢
    omega
  · rw [keyOf_A hz, keyOf_Q hC]
    have h1 := (lt_iff_lo_lt_gap hC hf hz (Q j)).1 h
    simp only [toExt]
    omega
  · rw [keyOf_A hz, keyOf_A hy]
    have : lo Q z < lo Q y := by
      rcases hC.trich hz hy with h' | rfl | h'
      · exact lo_lt_lo hz h'
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_asymm (hmono h'))
    omega

/-- A linear extension is the ranking by the keys of its encoding. -/
theorem ofKey_toExt (hC : Config Q) {f : α → Fin (Fintype.card α)} (hf : f ∈ LinExt α) :
    ofKey (keyOf Q (toExt Q f)) = f := by
  refine (eq_ofKey (mem_linExt.1 hf).1 fun y z => ⟨keyOf_toExt_lt hC hf, fun h => ?_⟩).symm
  rcases lt_trichotomy (f z) (f y) with h' | h' | h'
  · exact h'
  · rw [(mem_linExt.1 hf).1.1 h'] at h; exact absurd h (lt_irrefl _)
  · exact absurd (keyOf_toExt_lt hC hf h') (lt_asymm h)

/-! ### From the gap model to linear extensions -/

theorem keyOf_injective (hC : Config Q) {x : Ext} (hx : x ∈ X (profL Q) (profU Q)) :
    Function.Injective (keyOf Q x) := by
  obtain ⟨κ, K, g⟩ := x
  have hv := (mem_X'.1 hx).2.2.2.2
  have hκK : κ ≤ K ∧ K ≤ 2 := by unfold Valid at hv; omega
  have hp := posQ_le κ K (by omega) hκK.2
  intro z y h
  rcases elem_cases Q z with ⟨i, rfl⟩ | hz <;> rcases elem_cases Q y with ⟨j, rfl⟩ | hy
  · rw [keyOf_Q hC, keyOf_Q hC] at h
    dsimp only at h
    have := hp i; have := hp j
    rw [posQ_inj hκK.1 (by omega : posQ κ K i = posQ κ K j)]
  · rw [keyOf_Q hC, keyOf_A hy] at h; dsimp only at h; have := hp i; omega
  · rw [keyOf_A hz, keyOf_Q hC] at h; dsimp only at h; have := hp j; omega
  · rw [keyOf_A hz, keyOf_A hy] at h
    exact lo_injOn hC hz hy (by omega)

theorem keyOf_lt_of_lt (hC : Config Q) {x : Ext} (hx : x ∈ X (profL Q) (profU Q)) {z y : α}
    (h : z < y) : keyOf Q x z < keyOf Q x y := by
  obtain ⟨κ, K, g⟩ := x
  have hv := (mem_X'.1 hx).2.2.2.2
  have hb : ∀ i, profL Q i ≤ g i ∧ g i ≤ profU Q i := (mem_X.1 hx).1
  have hκK : κ ≤ K ∧ K ≤ 2 := by unfold Valid at hv; omega
  have hp := posQ_le κ K (by omega) hκK.2
  rcases elem_cases Q z with ⟨i, rfl⟩ | hz <;> rcases elem_cases Q y with ⟨j, rfl⟩ | hy
  · rw [keyOf_Q hC, keyOf_Q hC]; dsimp only
    have e1 := below2_cases κ K 1 hκK.1; have e2 := below2_cases κ K 2 hκK.1
    unfold Valid at hv
    rcases hC.lt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [posQ, v4_0, v4_1, v4_2, v4_3] <;> omega
  · rw [keyOf_Q hC, keyOf_A hy]; dsimp only
    have h1 := sub_hi_le_lo hC hy h
    have h2 : g i ≤ #(chainA Q) - hi Q (Q i) := (hb i).2
    have := hp i
    omega
  · rw [keyOf_A hz, keyOf_Q hC]; dsimp only
    have h1 := lo_lt_lo hz h
    have h2 : lo Q (Q j) ≤ g j := (hb j).1
    omega
  · rw [keyOf_A hz, keyOf_A hy]
    have := lo_lt_lo hz h
    omega

/-- Ranking by the keys of a gap-model extension gives a linear extension. -/
theorem ofKey_mem_linExt (hC : Config Q) {x : Ext} (hx : x ∈ X (profL Q) (profU Q)) :
    ofKey (keyOf Q x) ∈ LinExt α :=
  ofKey_mem (keyOf_injective hC hx) fun _ _ h => keyOf_lt_of_lt hC hx h

/-- Encoding the ranking by the keys of `x` returns `x` (Lemma 2.2, second half). -/
theorem toExt_ofKey (hC : Config Q) {x : Ext} (hx : x ∈ X (profL Q) (profU Q)) :
    toExt Q (ofKey (keyOf Q x)) = x := by
  have hk := keyOf_injective hC hx
  have hlt : ∀ z y : α, ((ofKey (keyOf Q x) z : ℕ) < ofKey (keyOf Q x) y ↔
      keyOf Q x z < keyOf Q x y) := fun z y => Fin.lt_def.symm.trans (ofKey_lt_iff hk)
  obtain ⟨κ, K, g⟩ := x
  have hv := (mem_X'.1 hx).2.2.2.2
  have hb : ∀ i, profL Q i ≤ g i ∧ g i ≤ profU Q i := (mem_X.1 hx).1
  have hκK : κ ≤ K ∧ K ≤ 2 := by unfold Valid at hv; omega
  have hp := posQ_le κ K (by omega) hκK.2
  obtain ⟨hκ, hK⟩ := below2_keys hv
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show below2 (ofKey (keyOf Q (κ, K, g)) (Q 2) : ℕ) (ofKey (keyOf Q (κ, K, g)) (Q 3))
      (ofKey (keyOf Q (κ, K, g)) (Q 0)) = κ
    rw [below2_congr (hlt (Q 2) (Q 0)) (hlt (Q 3) (Q 0)), keyOf_Q hC, keyOf_Q hC, keyOf_Q hC]
    exact hκ
  · show below2 (ofKey (keyOf Q (κ, K, g)) (Q 2) : ℕ) (ofKey (keyOf Q (κ, K, g)) (Q 3))
      (ofKey (keyOf Q (κ, K, g)) (Q 1)) = K
    rw [below2_congr (hlt (Q 2) (Q 1)) (hlt (Q 3) (Q 1)), keyOf_Q hC, keyOf_Q hC, keyOf_Q hC]
    exact hK
  · funext i
    show #((chainA Q).filter fun a => ofKey (keyOf Q (κ, K, g)) a <
      ofKey (keyOf Q (κ, K, g)) (Q i)) = g i
    have hpi := hp i
    rw [filter_congr (q := fun a => lo Q a < g i) fun a ha => by
      rw [ofKey_lt_iff hk, keyOf_A ha, keyOf_Q hC]; dsimp only; omega]
    have : g i ≤ #(chainA Q) - hi Q (Q i) := (hb i).2
    exact card_lo_lt hC (by omega)

/-! ### Counting -/

/-- **Lemma 2.2.** The gap encoding is a bijection from the linear extensions in an event `E`
onto the gap-model extensions satisfying the corresponding predicate `p`. -/
noncomputable def extEquiv (hC : Config Q) (E : (α → Fin (Fintype.card α)) → Prop)
    (p : Ext → Prop) [DecidablePred p] (h : ∀ f ∈ LinExt α, E f ↔ p (toExt Q f)) :
    {f // f ∈ LinExt α ∧ E f} ≃ {x // x ∈ (X (profL Q) (profU Q)).filter p} where
  toFun f := ⟨toExt Q f.1, mem_filter.2 ⟨toExt_mem hC f.2.1, (h f.1 f.2.1).1 f.2.2⟩⟩
  invFun x := ⟨ofKey (keyOf Q x.1), ofKey_mem_linExt hC (mem_filter.1 x.2).1,
    (h _ (ofKey_mem_linExt hC (mem_filter.1 x.2).1)).2
      (by rw [toExt_ofKey hC (mem_filter.1 x.2).1]; exact (mem_filter.1 x.2).2)⟩
  left_inv f := Subtype.ext (ofKey_toExt hC f.2.1)
  right_inv x := Subtype.ext (toExt_ofKey hC (mem_filter.1 x.2).1)

theorem card_event (hC : Config Q) (E : (α → Fin (Fintype.card α)) → Prop) (p : Ext → Prop)
    [DecidablePred p] (h : ∀ f ∈ LinExt α, E f ↔ p (toExt Q f)) :
    Nat.card {f // f ∈ LinExt α ∧ E f} = num (profL Q) (profU Q) p := by
  rw [Nat.card_congr (extEquiv hC E p h)]
  exact Nat.card_eq_finsetCard _

/-- The number of linear extensions is the number of gap-model extensions. -/
theorem card_linExt (hC : Config Q) : Nat.card (LinExt α) = ext (profL Q) (profU Q) := by
  have := card_event hC (fun _ => True) (fun _ => True) fun _ _ => Iff.rfl
  rw [num_true] at this
  rw [← this]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)

/-- The chain events `q ≺ a` in the gap model: `q` precedes the chain element of rank `j` iff
`g_q ≤ j`. -/
theorem event_chain (hC : Config Q) {f : α → Fin (Fintype.card α)} (hf : f ∈ LinExt α) {a : α}
    (ha : a ∈ chainA Q) (i : Fin 4) : f (Q i) < f a ↔ (toExt Q f).2.2 i ≤ lo Q a := by
  have hne : f a ≠ f (Q i) := fun e => mem_chainA.1 ha i ((mem_linExt.1 hf).1.1 e)
  rw [show (toExt Q f).2.2 i = gapOf Q f (Q i) from rfl, ← not_lt,
    ← lt_iff_lo_lt_gap hC hf ha]
  exact ⟨fun h h' => lt_asymm h h', fun h => lt_of_le_of_ne (not_lt.1 h) hne.symm⟩

end Encoding

end TwoPairs
