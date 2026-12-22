import MathProofs.DesignatedAntichainBalance.MarkedGap
import MathProofs.DesignatedAntichainBalance.Perimeter
import MathProofs.DesignatedAntichainBalance.OmissionRamsey

/-!
# Actual Marked-Gap Endpoint Constraints and Abstract Nine-Label Obstructions

Formalizes the unconditional full-poset marked-gap constraints for cap-`(2, 2)` designated
antichains `T` with `|T| ≥ 5` (`balance-nine-actual-marked-gaps.md`), plus the general
second-slot competition theorem `marked_gap_addSlot2_competition` reused in `UnilateralPin.lean`:
- `marked_gap_addSlot2_competition`: for any finite poset `Q`, mark `m₀ : Q`, and
  `E₁ ⊆ E₂, E₃ ⊆ {d < m₀}`, `(W(E₁, E₂) - W(E₁, E₂ ∪ E₃)) * (W(E₁, E₃) - W(E₁, E₂ ∪ E₃)) ≤
  W(E₁, E₂ ∪ E₃)^2`,
- `endCount` / `endProb`: exact observable counts and probabilities of ordered endpoint 4-tuples
  `(i, j; k, l)` (first two and last two labels of `T` in a linear extension),
- `endCount_eq_marked_gap`: exact identification of `endCount T i j k l` with a two-slot
  `AddSlot2` marked-gap expectation on the right-anchored base poset `RightBase`,
- `second_slot_competition`: `(W_ij - B_i)(W_ih - B_i) ≤ B_i^2` and the purely observable
  `W_ij * W_ih ≤ W_ir * (W_ij + W_ih)`,
- `reverse_moment_bound`: `W_ij^2 * C ≤ 4 * (C + B_i)^2 * W_ji`,
- `heavy_first_budget_le_two`: for fixed right pair `(k, l)`, at most two first labels `i` can have
  any `j` with `18 * C < W_ij`,
- `S9Mixture` and `S9_obstruction`: exact 13-pattern sparse obstruction (`total = 92`,
  `min bias = 33/92`, unique `(a, c, d)` and `(a, b, d)` continuations),
- `M9_not_realizable` and `S9_not_realizable`: neither `M9` (for any uniform mixing `β ≤ 995/1000`,
  in particular `β = 1/20`) nor `S9` (at `β = 1/20`) can arise as the endpoint distribution of any
  actual cap-`(2, 2)` poset on 9 labels.
-/

namespace DesignatedAntichainBalance

open Finset MeasureTheory PosetSharedMiddle

section GeneralAddSlot2Competition

variable {Q : Type*} [PartialOrder Q] [Fintype Q]

/-- Lifts a lower constraint set `E ⊆ Q` together with the first added slot `none` into
`AddSlot1 Q m₀ E₁ hE₁`. -/
def liftSlot1Set [DecidableEq Q] {m₀ : Q} {E₁ : Finset Q} {hE₁ : ∀ d ∈ E₁, d < m₀}
    (E : Finset Q) : Finset (AddSlot1 Q m₀ E₁ hE₁) :=
  insert ⟨none⟩ (E.map ⟨fun q => ⟨some q⟩, fun _ _ h => Option.some.inj (congrArg AddSlot1.val h)⟩)

omit [Fintype Q] in
private lemma liftSlot1Set_lt [DecidableEq Q] {m₀ : Q} {E₁ E : Finset Q}
    {hE₁ : ∀ d ∈ E₁, d < m₀} (hE : ∀ d ∈ E, d < m₀) :
    ∀ d ∈ liftSlot1Set (hE₁ := hE₁) E, d < (⟨some m₀⟩ : AddSlot1 Q m₀ E₁ hE₁) := by
  intro d hd
  simp only [liftSlot1Set, Finset.mem_insert, Finset.mem_map] at hd
  rcases hd with rfl | ⟨q, hq, rfl⟩
  · exact le_rfl
  · exact hE q hq

omit [Fintype Q] in
private lemma liftSlot1Set_union [DecidableEq Q] {m₀ : Q} {E₁ E₂ E₃ : Finset Q}
    {hE₁ : ∀ d ∈ E₁, d < m₀} :
    liftSlot1Set (hE₁ := hE₁) E₂ ∪ liftSlot1Set (hE₁ := hE₁) E₃ =
      liftSlot1Set (hE₁ := hE₁) (E₂ ∪ E₃) := by
  ext d
  simp only [liftSlot1Set, Finset.mem_union, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro ((rfl | ⟨a, ha, rfl⟩) | (rfl | ⟨a, ha, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr ⟨a, Or.inl ha, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, Or.inr ha, rfl⟩
  · rintro (rfl | ⟨a, ha | ha, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)

/-- Order isomorphism between `AddSlot1 (AddSlot1 Q m₀ E₁) (some m₀) (liftSlot1Set E₂)` and
`AddSlot2 Q m₀ E₁ E₂` for `E₁ ⊆ E₂ ⊆ {d < m₀}`. -/
def addSlot1AddSlot1EquivAddSlot2 [DecidableEq Q] {m₀ : Q} {E₁ E₂ : Finset Q}
    {hE₁ : ∀ d ∈ E₁, d < m₀} {hsub : E₁ ⊆ E₂} {hE₂ : ∀ d ∈ E₂, d < m₀} :
    AddSlot1 (AddSlot1 Q m₀ E₁ hE₁) ⟨some m₀⟩ (liftSlot1Set (hE₁ := hE₁) E₂)
        (liftSlot1Set_lt hE₂) ≃o
      AddSlot2 Q m₀ E₁ E₂ hsub hE₂ := by
  let toF : AddSlot1 (AddSlot1 Q m₀ E₁ hE₁) ⟨some m₀⟩ (liftSlot1Set (hE₁ := hE₁) E₂)
      (liftSlot1Set_lt hE₂) → AddSlot2 Q m₀ E₁ E₂ hsub hE₂ := fun a =>
    match a.val with
    | none => ⟨.inl 1⟩
    | some ⟨none⟩ => ⟨.inl 0⟩
    | some ⟨some q⟩ => ⟨.inr q⟩
  let invF : AddSlot2 Q m₀ E₁ E₂ hsub hE₂ →
      AddSlot1 (AddSlot1 Q m₀ E₁ hE₁) ⟨some m₀⟩ (liftSlot1Set (hE₁ := hE₁) E₂)
        (liftSlot1Set_lt hE₂) := fun b =>
    match b.val with
    | .inl 0 => ⟨some ⟨none⟩⟩
    | .inl 1 => ⟨none⟩
    | .inr q => ⟨some ⟨some q⟩⟩
  have hleft : Function.LeftInverse invF toF := by
    intro a; rcases a with ⟨none | ⟨none | q⟩⟩ <;> rfl
  have hright : Function.RightInverse invF toF := by
    intro b; rcases b with ⟨i | q⟩
    · fin_cases i <;> rfl
    · rfl
  have hlt : ∀ a b, a < b ↔ toF a < toF b := by
    intro a b
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩
    rcases va with _ | ⟨_ | xa⟩ <;> rcases vb with _ | ⟨_ | xb⟩
    · simp [toF, LT.lt, addSlot1Lt, addSlot2Lt]
    · simp only [toF, LT.lt, addSlot1Lt, addSlot2Lt]
      constructor
      · intro h
        rcases h with h | h
        · cases h
        · obtain ⟨d, hd, hm⟩ := h
          exact lt_irrefl m₀ (lt_of_le_of_lt hm (hE₁ d hd))
      · intro h; exact False.elim h
    · simp only [toF, LT.lt, addSlot1Lt, addSlot2Lt]
      constructor
      · intro h; rcases h with h | h
        · exact (Option.some.inj (congrArg AddSlot1.val h)).le
        · exact le_of_lt h
      · intro h; rcases eq_or_lt_of_le h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr h'
    · simp only [toF, LT.lt, addSlot1Lt, addSlot2Lt]
      exact ⟨fun _ => trivial, fun _ => ⟨⟨none⟩, by simp [liftSlot1Set], le_rfl⟩⟩
    · simp [toF, LT.lt, addSlot1Lt, addSlot2Lt]
    · simp [toF, LT.lt, addSlot1Lt, addSlot2Lt]
    · simp only [toF, LT.lt, addSlot1Lt, addSlot2Lt]
      constructor
      · rintro ⟨d, hd, hxd⟩
        simp only [liftSlot1Set, Finset.mem_insert, Finset.mem_map] at hd
        rcases hd with rfl | ⟨q, hq, rfl⟩
        · rcases hxd with heq | hlt
          · cases heq
          · obtain ⟨d', hd', hxd'⟩ := hlt
            exact ⟨d', hsub hd', hxd'⟩
        · rcases hxd with heq | hlt
          · exact ⟨q, hq, (Option.some.inj (congrArg AddSlot1.val heq)).le⟩
          · exact ⟨q, hq, hlt.le⟩
      · rintro ⟨d, hd, hxd⟩
        refine ⟨⟨some d⟩,
          Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨d, hd, rfl⟩), ?_⟩
        rcases eq_or_lt_of_le hxd with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr hlt
    · simp [toF, LT.lt, addSlot1Lt, addSlot2Lt]
    · simp [toF, LT.lt, addSlot1Lt, addSlot2Lt]
  refine
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro a b
        constructor
        · intro hab
          rcases eq_or_lt_of_le hab with heq | h
          · exact (hleft.injective heq).le
          · exact ((hlt a b).2 h).le
        · intro hab
          rcases eq_or_lt_of_le hab with rfl | h
          · exact le_rfl
          · exact ((hlt a b).1 h).le }

lemma card_linExt_addSlot2_eq_addSlot1 [DecidableEq Q] (m₀ : Q) (E₁ E₂ : Finset Q)
    (hE₁ : ∀ d ∈ E₁, d < m₀) (hsub : E₁ ⊆ E₂) (hE₂ : ∀ d ∈ E₂, d < m₀) :
    Nat.card (LinExt (AddSlot2 Q m₀ E₁ E₂ hsub hE₂)) =
      Nat.card (LinExt (AddSlot1 (AddSlot1 Q m₀ E₁ hE₁) ⟨some m₀⟩
        (liftSlot1Set (hE₁ := hE₁) E₂) (liftSlot1Set_lt hE₂))) := by
  let iso := addSlot1AddSlot1EquivAddSlot2 (Q := Q) (m₀ := m₀) (E₁ := E₁) (E₂ := E₂)
    (hE₁ := hE₁) (hsub := hsub) (hE₂ := hE₂)
  refine (Nat.card_congr ?_).symm
  have hcard : Fintype.card (AddSlot1 (AddSlot1 Q m₀ E₁ hE₁) ⟨some m₀⟩
      (liftSlot1Set (hE₁ := hE₁) E₂) (liftSlot1Set_lt hE₂)) =
      Fintype.card (AddSlot2 Q m₀ E₁ E₂ hsub hE₂) :=
    Fintype.card_congr iso.toEquiv
  exact
    { toFun := fun L =>
        ⟨(iso.symm.toEquiv.trans L.1).trans (finCongr hcard), fun a b hab => by
          change (L.1 (iso.symm a)).val < (L.1 (iso.symm b)).val
          exact L.2 (iso.symm.strictMono hab)⟩
      invFun := fun L =>
        ⟨(iso.toEquiv.trans L.1).trans (finCongr hcard.symm), fun a b hab => by
          change (L.1 (iso a)).val < (L.1 (iso b)).val
          exact L.2 (iso.strictMono hab)⟩
      left_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (iso.symm (iso x))).val = (L.1 x).val
        rw [iso.symm_apply_apply]
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (iso (iso.symm x))).val = (L.1 x).val
        rw [iso.apply_symm_apply] }

/-- **General Second-Slot Marked-Gap Competition**: for any finite poset `Q`, mark `m₀ : Q`, and
`E₁ ⊆ E₂, E₃ ⊆ {d < m₀}`, writing `W(E) = E_Q[G_{E₁} G_E - G_E^2 / 2]`,
`(W(E₂) - W(E₂ ∪ E₃)) * (W(E₃) - W(E₂ ∪ E₃)) ≤ W(E₂ ∪ E₃)^2`. -/
theorem marked_gap_addSlot2_competition [DecidableEq Q] (m₀ : Q) (E₁ E₂ E₃ : Finset Q)
    (h12 : E₁ ⊆ E₂) (h13 : E₁ ⊆ E₃)
    (hE₂ : ∀ d ∈ E₂, d < m₀) (hE₃ : ∀ d ∈ E₃, d < m₀) :
    let W (E : Finset Q) :=
      polyExpect (fun x => gap m₀ E₁ x * gap m₀ E x - gap m₀ E x ^ 2 / 2)
    (W E₂ - W (E₂ ∪ E₃)) * (W E₃ - W (E₂ ∪ E₃)) ≤ W (E₂ ∪ E₃) ^ 2 := by
  intro W
  have hE₁ : ∀ d ∈ E₁, d < m₀ := fun d hd => hE₂ d (h12 hd)
  have h123 : E₁ ⊆ E₂ ∪ E₃ := h12.trans Finset.subset_union_left
  have hE23 : ∀ d ∈ E₂ ∪ E₃, d < m₀ := fun d hd => by
    rcases Finset.mem_union.1 hd with h | h; exact hE₂ d h; exact hE₃ d h
  let Q₁ := AddSlot1 Q m₀ E₁ hE₁
  let m₁ : Q₁ := ⟨some m₀⟩
  have hprod := marked_gap_rank1_product m₁
    (liftSlot1Set (hE₁ := hE₁) E₂) (liftSlot1Set (hE₁ := hE₁) E₃)
    (liftSlot1Set_lt hE₂) (liftSlot1Set_lt hE₃)
  rw [liftSlot1Set_union] at hprod
  let c₁ : ℝ := ((Fintype.card Q₁ + 1 : ℕ) : ℝ) * (Nat.card (LinExt Q₁) : ℝ)
  let c₂ : ℝ := ((Fintype.card Q + 2 : ℕ) : ℝ) * ((Fintype.card Q + 1 : ℕ) : ℝ) *
    (Nat.card (LinExt Q) : ℝ)
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]
    have h1 : (0 : ℝ) < (Nat.card (LinExt Q₁) : ℝ) := by
      exact_mod_cast card_linExt_pos (α := Q₁)
    positivity
  have hc₂_pos : 0 < c₂ := by
    dsimp only [c₂]
    have h1 : (0 : ℝ) < (Nat.card (LinExt Q) : ℝ) := by
      exact_mod_cast card_linExt_pos (α := Q)
    positivity
  have hrel : ∀ (E : Finset Q) (hsub : E₁ ⊆ E) (hE : ∀ d ∈ E, d < m₀),
      c₂ * W E = c₁ * polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) E)) := by
    intro E hsub hE
    have hA := card_linExt_addSlot2 m₀ E₁ E hsub hE
    have hB := card_linExt_addSlot1 m₁ (liftSlot1Set (hE₁ := hE₁) E) (liftSlot1Set_lt hE)
    have hC := card_linExt_addSlot2_eq_addSlot1 m₀ E₁ E hE₁ hsub hE
    dsimp only [c₁, c₂, W]
    rw [← hA, ← hB]
    exact_mod_cast hC
  have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg c₁)
  have hlhs : c₁ ^ 2 *
      ((polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) E₂)) -
        polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) (E₂ ∪ E₃)))) *
       (polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) E₃)) -
        polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) (E₂ ∪ E₃))))) =
      c₂ ^ 2 * ((W E₂ - W (E₂ ∪ E₃)) * (W E₃ - W (E₂ ∪ E₃))) := by
    have h2 := hrel E₂ h12 hE₂
    have h3 := hrel E₃ h13 hE₃
    have h23 := hrel (E₂ ∪ E₃) h123 hE23
    calc _ = (c₁ * polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) E₂)) -
                c₁ * polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) (E₂ ∪ E₃)))) *
              (c₁ * polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) E₃)) -
                c₁ * polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) (E₂ ∪ E₃)))) := by ring
      _ = (c₂ * W E₂ - c₂ * W (E₂ ∪ E₃)) * (c₂ * W E₃ - c₂ * W (E₂ ∪ E₃)) := by rw [h2, h3, h23]
      _ = _ := by ring
  have hrhs : c₁ ^ 2 * polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) (E₂ ∪ E₃))) ^ 2 =
      c₂ ^ 2 * W (E₂ ∪ E₃) ^ 2 := by
    have h23 := hrel (E₂ ∪ E₃) h123 hE23
    calc _ = (c₁ * polyExpect (gap m₁ (liftSlot1Set (hE₁ := hE₁) (E₂ ∪ E₃)))) ^ 2 := by ring
      _ = (c₂ * W (E₂ ∪ E₃)) ^ 2 := by rw [h23]
      _ = _ := by ring
  rw [hlhs, hrhs] at hmul
  exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hc₂_pos)

end GeneralAddSlot2Competition

section EndpointCounts

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- A linear extension `L` has ordered endpoint 4-tuple `(i, j; k, l)` on `T` if `i` is first in
`T`, `j` is second in `T`, `k` is penultimate in `T`, and `l` is last in `T`. -/
def HasEndTuple (T : Finset α) (L : LinExt α) (i j k l : α) : Prop :=
  L.Before i j ∧ L.Before k l ∧
  (∀ t ∈ T, t ≠ i → t ≠ j → L.Before j t) ∧
  (∀ t ∈ T, t ≠ k → t ≠ l → L.Before t k)

/-- Exact count of linear extensions of `α` with ordered `T`-endpoint tuple `(i, j; k, l)`. -/
noncomputable def endCount (T : Finset α) (i j k l : α) : ℕ :=
  Nat.card {L : LinExt α // HasEndTuple T L i j k l}

/-- Probability that a uniform linear extension of `α` has ordered `T`-endpoint tuple
`(i, j; k, l)`. -/
noncomputable def endProb (T : Finset α) (i j k l : α) : ℝ :=
  prob (fun L : LinExt α => HasEndTuple T L i j k l)

theorem endProb_eq_div (T : Finset α) (i j k l : α) :
    endProb T i j k l = (endCount T i j k l : ℝ) / (Nat.card (LinExt α) : ℝ) :=
  rfl

end EndpointCounts

section RightAnchoredTemplate

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- The right-anchored base poset obtained by deleting the first two slots of `T`, fixing the
last two slots to `(k, l)`, and keeping an ordered chain of `T.card - 2` slots `s_2 < ... < s_{m-1}`
together with all outsiders `α \ T`. -/
@[ext]
structure RightBase (T : Finset α) (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    (k l : α) (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) where
  val : Fin (T.card - 2) ⊕ {x : α // x ∉ T}

instance [DecidableEq α] (T : Finset α) (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    (k l : α) (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) :
    DecidableEq (RightBase T hT hcaps hcard k l hk hl hkl) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨RightBase.ext, congrArg RightBase.val⟩

instance [DecidableEq α] (T : Finset α) (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    (k l : α) (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) :
    Fintype (RightBase T hT hcaps hcard k l hk hl hkl) :=
  Fintype.ofEquiv (Fin (T.card - 2) ⊕ {x : α // x ∉ T})
    { toFun := RightBase.mk, invFun := RightBase.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Strict order on `RightBase`: all `lowerDist T` lie below every slot, and `upperDist T`
elements lie above slots according to the right pair `(k, l)`. -/
def rightBaseLt {T : Finset α} {hT : IsDesignatedAntichain T}
    {hcaps : HasSideCaps T 2 2} {hcard : 5 ≤ T.card}
    {k l : α} {hk : k ∈ T} {hl : l ∈ T} {hkl : k ≠ l}
    (a b : RightBase T hT hcaps hcard k l hk hl hkl) : Prop :=
  match a.val, b.val with
  | .inl p, .inl r => p < r
  | .inr x, .inr y => x.1 < y.1
  | .inr x, .inl _ => x.1 ∈ lowerDist T
  | .inl p, .inr y =>
      y.1 ∈ upperDist T ∧
      (p.val ≤ T.card - 5 ∨
        (p.val = T.card - 4 ∧ ¬ (k ∈ omissionSet T y.1 ∧ l ∈ omissionSet T y.1)) ∨
        (p.val = T.card - 3 ∧ l ∉ omissionSet T y.1))

private lemma lowerDist_downward {T : Finset α} {x y : α}
    (hxT : x ∉ T) (hy : y ∈ lowerDist T) (hxy : x < y) : x ∈ lowerDist T := by
  obtain ⟨_, t, ht, hyt⟩ := mem_lowerDist.1 hy
  exact mem_lowerDist.2 ⟨hxT, t, ht, hxy.trans hyt⟩

private lemma upperDist_upward {T : Finset α} {x y : α}
    (hyT : y ∉ T) (hx : x ∈ upperDist T) (hxy : x < y) : y ∈ upperDist T := by
  obtain ⟨_, t, ht, htx⟩ := mem_upperDist.1 hx
  exact mem_upperDist.2 ⟨hyT, t, ht, htx.trans hxy⟩

private lemma not_mem_omission_upward {T : Finset α} (hT : IsDesignatedAntichain T)
    {t x y : α} (ht : t ∈ T) (hx : x ∈ upperDist T) (hxy : x < y)
    (hno : t ∉ omissionSet T x) : t ∉ omissionSet T y := by
  have htx : t < x := lt_of_mem_upperDist_not_mem_omission hT hx ht hno
  intro hmem
  exact (mem_omissionSet.1 hmem).2.2 (htx.trans hxy).le

instance instPartialOrderRightBase (T : Finset α) (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    (k l : α) (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) :
    PartialOrder (RightBase T hT hcaps hcard k l hk hl hkl) where
  le a b := a = b ∨ rightBaseLt a b
  lt a b := rightBaseLt a b
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · right
        rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
        rcases va with pa | xa <;> rcases vb with pb | xb <;> rcases vc with pc | xc
        · exact lt_trans h1 h2
        · refine ⟨h2.1, ?_⟩
          have hlt : pa.val < pb.val := h1
          rcases h2.2 with hle | ⟨heq, _⟩ | ⟨heq, hl_no⟩
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · by_cases hpa : pa.val ≤ T.card - 5
            · exact Or.inl hpa
            · refine Or.inr (Or.inl ⟨by omega, fun hboth => hl_no hboth.2⟩)
        · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) h2 h1.1)
        · refine ⟨upperDist_upward xc.2 h1.1 h2, ?_⟩
          rcases h1.2 with hle | ⟨heq, hkl_no⟩ | ⟨heq, hl_no⟩
          · exact Or.inl hle
          · refine Or.inr (Or.inl ⟨heq, fun hboth => ?_⟩)
            by_cases hk1 : k ∈ omissionSet T xb.1
            · by_cases hl1 : l ∈ omissionSet T xb.1
              · exact hkl_no ⟨hk1, hl1⟩
              · exact not_mem_omission_upward hT hl h1.1 h2 hl1 hboth.2
            · exact not_mem_omission_upward hT hk h1.1 h2 hk1 hboth.1
          · exact Or.inr (Or.inr ⟨heq, not_mem_omission_upward hT hl h1.1 h2 hl_no⟩)
        · exact h1
        · exact lt_of_lowerDist_upperDist_of_caps hT hcaps (by omega) h1 h2.1
        · exact lowerDist_downward xa.2 h2 h1
        · exact lt_trans h1 h2
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exfalso
        rcases a with ⟨va⟩; rcases b with ⟨vb⟩
        rcases va with pa | xa <;> rcases vb with pb | xb
        · exact lt_asymm h1 h2
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) h2 h1.1
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) h1 h2.1
        · exact lt_asymm h1 h2
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (heq | h2)
      · subst heq
        rcases b with ⟨pb | xb⟩
        · exact lt_irrefl _ h
        · exact lt_irrefl _ h
      · rcases a with ⟨pa | xa⟩ <;> rcases b with ⟨pb | xb⟩
        · exact lt_asymm h h2
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) h2 h.1
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) h h2.1
        · exact lt_asymm h h2
    · rintro ⟨rfl | h, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact h

/-- Mark `s_2` in `RightBase`. -/
def rbMark {T : Finset α} {hT : IsDesignatedAntichain T}
    {hcaps : HasSideCaps T 2 2} {hcard : 5 ≤ T.card}
    {k l : α} {hk : k ∈ T} {hl : l ∈ T} {hkl : k ≠ l} :
    RightBase T hT hcaps hcard k l hk hl hkl :=
  ⟨.inl ⟨0, by omega⟩⟩

/-- All lower distinguishers inside `RightBase`. -/
noncomputable def rbD [DecidableEq α] {T : Finset α} {hT : IsDesignatedAntichain T}
    {hcaps : HasSideCaps T 2 2} {hcard : 5 ≤ T.card}
    {k l : α} {hk : k ∈ T} {hl : l ∈ T} {hkl : k ≠ l} :
    Finset (RightBase T hT hcaps hcard k l hk hl hkl) :=
  @Finset.filter _ (fun q => match q.val with | .inr x => x.1 ∈ lowerDist T | .inl _ => False)
    (Classical.decPred _) Finset.univ

/-- Lower distinguishers below `i` (i.e. not omitting `i`) inside `RightBase`. -/
noncomputable def rbE [DecidableEq α] {T : Finset α} {hT : IsDesignatedAntichain T}
    {hcaps : HasSideCaps T 2 2} {hcard : 5 ≤ T.card}
    {k l : α} {hk : k ∈ T} {hl : l ∈ T} {hkl : k ≠ l} (i : α) :
    Finset (RightBase T hT hcaps hcard k l hk hl hkl) :=
  @Finset.filter _ (fun q => match q.val with
      | .inr x => x.1 ∈ lowerDist T ∧ i ∉ omissionSet T x.1
      | .inl _ => False)
    (Classical.decPred _) Finset.univ

lemma rbD_lt_mark [DecidableEq α] {T : Finset α} {hT : IsDesignatedAntichain T}
    {hcaps : HasSideCaps T 2 2} {hcard : 5 ≤ T.card}
    {k l : α} {hk : k ∈ T} {hl : l ∈ T} {hkl : k ≠ l}
    (d : RightBase T hT hcaps hcard k l hk hl hkl)
    (hd : d ∈ rbD (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
      (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl)) :
    d < rbMark := by
  rcases d with ⟨p | x⟩
  · simp [rbD] at hd
  · simp only [rbD, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact hd

lemma rbE_subset_rbD [DecidableEq α] {T : Finset α} {hT : IsDesignatedAntichain T}
    {hcaps : HasSideCaps T 2 2} {hcard : 5 ≤ T.card}
    {k l : α} {hk : k ∈ T} {hl : l ∈ T} {hkl : k ≠ l} (i : α) :
    rbE (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
      (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) i ⊆ rbD := by
  intro q hq
  rcases q with ⟨p | x⟩
  · simp [rbE] at hq
  · simp only [rbE, rbD, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq.1

lemma rbE_lt_mark [DecidableEq α] {T : Finset α} {hT : IsDesignatedAntichain T}
    {hcaps : HasSideCaps T 2 2} {hcard : 5 ≤ T.card}
    {k l : α} {hk : k ∈ T} {hl : l ∈ T} {hkl : k ≠ l} (i : α)
    (d : RightBase T hT hcaps hcard k l hk hl hkl) (hd : d ∈ rbE i) :
    d < rbMark :=
  rbD_lt_mark d (rbE_subset_rbD i hd)

lemma rbE_union_three_eq_rbD [DecidableEq α] {T : Finset α} {hT : IsDesignatedAntichain T}
    {hcaps : HasSideCaps T 2 2} {hcard : 5 ≤ T.card}
    {k l : α} {hk : k ∈ T} {hl : l ∈ T} {hkl : k ≠ l}
    {i₁ i₂ i₃ : α} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    rbE (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
      (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) i₁ ∪
    rbE i₂ ∪ rbE i₃ = rbD := by
  ext q
  rcases q with ⟨p | x⟩
  · simp [rbE, rbD]
  · simp only [Finset.mem_union, rbE, rbD, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hx
      by_contra hnone
      have h1 : i₁ ∈ omissionSet T x.1 := by
        by_contra hc; exact hnone (Or.inl (Or.inl ⟨hx, hc⟩))
      have h2 : i₂ ∈ omissionSet T x.1 := by
        by_contra hc; exact hnone (Or.inl (Or.inr ⟨hx, hc⟩))
      have h3 : i₃ ∈ omissionSet T x.1 := by
        by_contra hc; exact hnone (Or.inr ⟨hx, hc⟩)
      have hsub : ({i₁, i₂, i₃} : Finset α) ⊆ omissionSet T x.1 := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have hc3 : ({i₁, i₂, i₃} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23]
        · simp [h12, h13]
      have hle := (Finset.card_le_card hsub).trans (hcaps.1 x.1 hx)
      omega

end RightAnchoredTemplate

section FixedMidBijection

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Middle elements of `T` outside `{i, j, k, l}`. -/
def midSet (T : Finset α) (i j k l : α) : Finset α :=
  T \ {i, j, k, l}

omit [PartialOrder α] [Fintype α] in
lemma card_midSet {T : Finset α} {i j k l : α} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (midSet T i j k l).card = T.card - 4 := by
  have hsub : ({i, j, k, l} : Finset α) ⊆ T := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
    · exact hl
  have hc4 : ({i, j, k, l} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hkl]
    · simp [hjk, hjl]
    · simp [hij, hik, hil]
  rw [midSet, Finset.card_sdiff_of_subset hsub, hc4]

/-- `L` orders `T` with first two `(i, j)`, middle ordering `π`, and last two `(k, l)`. -/
def HasFullMidOrd (T : Finset α) (i j k l : α)
    (π : Fin (T.card - 4) ≃ midSet T i j k l) (L : LinExt α) : Prop :=
  HasEndTuple T L i j k l ∧
  ∀ a b : Fin (T.card - 4), a < b → L.Before (π a).1 (π b).1

private lemma hasEndTuple_iff_exists_unique_mid {T : Finset α} {i j k l : α}
    (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (L : LinExt α) :
    HasEndTuple T L i j k l ↔ ∃! π : Fin (T.card - 4) ≃ midSet T i j k l,
      HasFullMidOrd T i j k l π L := by
  classical
  constructor
  · intro hend
    have hcm : Fintype.card (midSet T i j k l) = T.card - 4 := by
      rw [Fintype.card_coe]; exact card_midSet hi hj hk hl hij hik hil hjk hjl hkl
    let key : midSet T i j k l → ℕ := fun x => (L.1 x.1).val
    have hinj : Function.Injective key := fun x y h =>
      Subtype.ext (L.1.injective (Fin.ext h))
    let rnk : midSet T i j k l ≃ Fin (Fintype.card (midSet T i j k l)) :=
      lowerCountEquiv hinj
    let π : Fin (T.card - 4) ≃ midSet T i j k l := (finCongr hcm.symm).trans rnk.symm
    have hord : ∀ a b : Fin (T.card - 4), a < b → L.Before (π a).1 (π b).1 := by
      intro a b hab
      have hlt : finCongr hcm.symm a < finCongr hcm.symm b := by
        change a.val < b.val; exact hab
      have hkey : key (π a) < key (π b) := by
        have h := (lowerCountEquiv_lt_iff hinj (i := π a) (j := π b)).1
        have hlt' : rnk (π a) < rnk (π b) := by simpa [π, rnk] using hlt
        exact h hlt'
      exact hkey
    refine ⟨π, ⟨hend, hord⟩, ?_⟩
    intro π' ⟨_, hord'⟩
    have hcount : ∀ (τ : Fin (T.card - 4) ≃ midSet T i j k l),
        (∀ a b : Fin (T.card - 4), a < b → L.Before (τ a).1 (τ b).1) →
        ∀ x : midSet T i j k l,
          (τ.symm x).val = (Finset.univ.filter fun y : midSet T i j k l =>
            L.Before y.1 x.1).card := by
      intro τ hτ x
      have heq : Finset.univ.filter (fun y : midSet T i j k l => L.Before y.1 x.1) =
          (Finset.univ.filter fun c : Fin (T.card - 4) => c < τ.symm x).map τ.toEmbedding := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        constructor
        · intro hbef
          refine ⟨τ.symm y, ?_, τ.apply_symm_apply y⟩
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · have hxy : x = y := by have := congrArg τ heq; simpa using this
            rw [hxy] at hbef; exact lt_irrefl _ hbef
          · have hxb := hτ _ _ hgt
            rw [τ.apply_symm_apply, τ.apply_symm_apply] at hxb
            exact lt_asymm hbef hxb
        · rintro ⟨c, hc, rfl⟩
          simpa using hτ c (τ.symm x) hc
      rw [heq, Finset.card_map]
      have h1 : (Finset.univ.filter fun c : Fin (T.card - 4) => c < τ.symm x) =
          Finset.Iio (τ.symm x) := by ext c; simp
      rw [h1, Fin.card_Iio]
    have hsymm : π'.symm = π.symm := by
      ext x; rw [hcount π' hord' x, hcount π hord x]
    exact Equiv.symm_bijective.1 hsymm
  · rintro ⟨_, h, _⟩; exact h.1

/-- Underlying bijection between `AddSlot2 (RightBase ...) m₀ E₁ E₂` and `α` determined by
`(i, j, k, l)` and middle ordering `π`. -/
def slot2ToAlpha {T : Finset α} {hT : IsDesignatedAntichain T}
    {hcaps : HasSideCaps T 2 2} {hcard : 5 ≤ T.card}
    {k l : α} {hk : k ∈ T} {hl : l ∈ T} {hkl : k ≠ l}
    {i j : α} (hi : i ∈ T) (hj : j ∈ T)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (π : Fin (T.card - 4) ≃ midSet T i j k l)
    {E₁ E₂ : Finset (RightBase T hT hcaps hcard k l hk hl hkl)}
    {hsub : E₁ ⊆ E₂} {hE : ∀ d ∈ E₂, d < rbMark} :
    AddSlot2 (RightBase T hT hcaps hcard k l hk hl hkl) rbMark E₁ E₂ hsub hE ≃ α := by
  let Q := RightBase T hT hcaps hcard k l hk hl hkl
  let toF : AddSlot2 Q rbMark E₁ E₂ hsub hE → α := fun s =>
    match s.val with
    | .inl 0 => i
    | .inl 1 => j
    | .inr ⟨.inl p⟩ =>
        if hp : p.val < T.card - 4 then (π ⟨p.val, hp⟩).1
        else if p.val = T.card - 4 then k
        else l
    | .inr ⟨.inr x⟩ => x.1
  let invF : α → AddSlot2 Q rbMark E₁ E₂ hsub hE := fun x =>
    if hxi : x = i then ⟨.inl 0⟩
    else if hxj : x = j then ⟨.inl 1⟩
    else if hxk : x = k then ⟨.inr ⟨.inl ⟨T.card - 4, by omega⟩⟩⟩
    else if hxl : x = l then ⟨.inr ⟨.inl ⟨T.card - 3, by omega⟩⟩⟩
    else if hx : x ∈ T then
      have hxm : x ∈ midSet T i j k l := by
        simp only [midSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hx, by tauto⟩
      ⟨.inr ⟨.inl ⟨(π.symm ⟨x, hxm⟩).val, by have := (π.symm ⟨x, hxm⟩).isLt; omega⟩⟩⟩
    else ⟨.inr ⟨.inr ⟨x, hx⟩⟩⟩
  have hπ_not4 : ∀ a : Fin (T.card - 4),
      (π a).1 ∈ T ∧ (π a).1 ≠ i ∧ (π a).1 ≠ j ∧ (π a).1 ≠ k ∧ (π a).1 ≠ l := by
    intro a
    have hm := (π a).2
    simp only [midSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm
    exact ⟨hm.1, fun h => hm.2 (Or.inl h), fun h => hm.2 (Or.inr (Or.inl h)),
      fun h => hm.2 (Or.inr (Or.inr (Or.inl h))), fun h => hm.2 (Or.inr (Or.inr (Or.inr h)))⟩
  refine ⟨toF, invF, ?_, ?_⟩
  · intro s
    rcases s with ⟨v⟩
    rcases v with s2 | ⟨p | x⟩
    · fin_cases s2
      · simp [toF, invF]
      · simp [toF, invF, hij.symm]
    · dsimp only [toF]
      split_ifs with hp1 hp2
      · obtain ⟨hmT, hmi, hmj, hmk, hml⟩ := hπ_not4 ⟨p.val, hp1⟩
        simp only [invF, hmi, hmj, hmk, hml, hmT, ↓reduceDIte]
        have hsym : (π.symm ⟨(π ⟨p.val, hp1⟩).1, by
            simp only [midSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨hmT, by tauto⟩⟩).val = p.val := by
          have := π.symm_apply_apply ⟨p.val, hp1⟩
          exact congrArg Fin.val this
        exact AddSlot2.ext (congrArg Sum.inr (RightBase.ext (congrArg Sum.inl (Fin.ext hsym))))
      · simp only [invF, hik.symm, hjk.symm, ↓reduceDIte]
        exact AddSlot2.ext (congrArg Sum.inr (RightBase.ext (congrArg Sum.inl
          (Fin.ext hp2.symm))))
      · simp only [invF, hil.symm, hjl.symm, hkl.symm, ↓reduceDIte]
        have hplt : p.val < T.card - 2 := p.isLt
        exact AddSlot2.ext (congrArg Sum.inr (RightBase.ext (congrArg Sum.inl
          (Fin.ext (by dsimp only; omega)))))
    · have hxi : x.1 ≠ i := fun h => x.2 (h ▸ hi)
      have hxj : x.1 ≠ j := fun h => x.2 (h ▸ hj)
      have hxk : x.1 ≠ k := fun h => x.2 (h ▸ hk)
      have hxl : x.1 ≠ l := fun h => x.2 (h ▸ hl)
      simp [toF, invF, hxi, hxj, hxk, hxl, x.2]
  · intro x
    dsimp only [invF]
    split_ifs with h1 h2 h3 h4 h5
    · simp [toF, h1]
    · simp [toF, h2]
    · simp [toF, h3]
    · simp only [toF]
      have h1' : ¬ (T.card - 3 < T.card - 4) := by omega
      have h2' : ¬ (T.card - 3 = T.card - 4) := by omega
      simp [h1', h2', h4]
    · simp only [toF]
      have hlt : (π.symm ⟨x, by
        simp only [midSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨h5, by tauto⟩⟩).val < T.card - 4 := (π.symm _).isLt
      simp only [hlt, ↓reduceDIte]
      exact congrArg Subtype.val (π.apply_symm_apply ⟨x, by
        simp only [midSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨h5, by tauto⟩⟩)
    · simp [toF]

/-- Exact linear-extension count for a fixed middle ordering `π` equals the two-slot
`AddSlot2` count on `RightBase`. -/
theorem card_hasFullMidOrd_eq_addSlot2 {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l)
    {i j : α} (hi : i ∈ T) (hj : j ∈ T)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (π : Fin (T.card - 4) ≃ midSet T i j k l) :
    let Q := RightBase T hT hcaps hcard k l hk hl hkl
    let hsub : rbE i ⊆ rbE i ∪ rbE j := Finset.subset_union_left
    let hE : ∀ d ∈ (rbE i ∪ rbE j : Finset Q), d < rbMark := fun d hd => by
      rcases Finset.mem_union.1 hd with h | h
      · exact rbE_lt_mark i d h
      · exact rbE_lt_mark j d h
    Nat.card {L : LinExt α // HasFullMidOrd T i j k l π L} =
      Nat.card (LinExt (AddSlot2 Q rbMark (rbE i) (rbE i ∪ rbE j) hsub hE)) := by
  intro Q hsub hE
  let S := AddSlot2 Q rbMark (rbE i) (rbE i ∪ rbE j) hsub hE
  let e : S ≃ α := slot2ToAlpha hi hj hij hik hil hjk hjl π
  have he_0 : e ⟨.inl 0⟩ = i := rfl
  have he_1 : e ⟨.inl 1⟩ = j := rfl
  have he_k : e ⟨.inr ⟨.inl ⟨T.card - 4, by omega⟩⟩⟩ = k := by
    change (if hp : T.card - 4 < T.card - 4 then _
            else if T.card - 4 = T.card - 4 then k else l) = k
    simp
  have he_l : e ⟨.inr ⟨.inl ⟨T.card - 3, by omega⟩⟩⟩ = l := by
    change (if hp : T.card - 3 < T.card - 4 then _
            else if T.card - 3 = T.card - 4 then k else l) = l
    have h1 : ¬ (T.card - 3 < T.card - 4) := by omega
    have h2 : ¬ (T.card - 3 = T.card - 4) := by omega
    simp [h1, h2]
  have he_mid : ∀ a : Fin (T.card - 4),
      e ⟨.inr ⟨.inl ⟨a.val, by omega⟩⟩⟩ = (π a).1 := by
    intro a
    change (if hp : a.val < T.card - 4 then (π ⟨a.val, hp⟩).1 else _) = (π a).1
    simp [a.isLt]
  have he_out : ∀ x : {x : α // x ∉ T}, e ⟨.inr ⟨.inr x⟩⟩ = x.1 := fun _ => rfl
  have hmid_ne : ∀ a : Fin (T.card - 4),
      (π a).1 ∈ T ∧ (π a).1 ≠ i ∧ (π a).1 ≠ j ∧ (π a).1 ≠ k ∧ (π a).1 ≠ l := by
    intro a
    have hm := (π a).2
    simp only [midSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm
    exact ⟨hm.1, fun h => hm.2 (Or.inl h), fun h => hm.2 (Or.inr (Or.inl h)),
      fun h => hm.2 (Or.inr (Or.inr (Or.inl h))), fun h => hm.2 (Or.inr (Or.inr (Or.inr h)))⟩
  have hfwd : ∀ L : LinExt α, HasFullMidOrd T i j k l π L →
      ∀ a b : S, a < b → L.1 (e a) < L.1 (e b) := by
    intro L ⟨⟨hijL, hklL, hj_mid, hmid_k⟩, hπL⟩ a b hab
    have h0lt : ∀ p : Fin (T.card - 2), L.Before j (e ⟨.inr ⟨.inl p⟩⟩) := by
      intro p
      by_cases hp : p.val < T.card - 4
      · have hp_eq : p = ⟨(⟨p.val, hp⟩ : Fin (T.card - 4)).val, by omega⟩ := Fin.ext rfl
        rw [hp_eq, he_mid]
        obtain ⟨hmT, hmi, hmj, _, _⟩ := hmid_ne ⟨p.val, hp⟩
        exact hj_mid _ hmT hmi hmj
      · by_cases hpk : p.val = T.card - 4
        · rw [show p = ⟨T.card - 4, by omega⟩ from Fin.ext hpk, he_k]
          exact hj_mid k hk hik.symm hjk.symm
        · have hpl : p.val = T.card - 3 := by have := p.isLt; omega
          rw [show p = ⟨T.card - 3, by omega⟩ from Fin.ext hpl, he_l]
          exact hj_mid l hl hil.symm hjl.symm
    have hslot_mono : ∀ p r : Fin (T.card - 2), p < r →
        L.Before (e ⟨.inr ⟨.inl p⟩⟩) (e ⟨.inr ⟨.inl r⟩⟩) := by
      intro p r hpr
      by_cases hr : r.val < T.card - 4
      · have hp : p.val < T.card - 4 := lt_trans hpr hr
        have hp_eq : p = ⟨(⟨p.val, hp⟩ : Fin (T.card - 4)).val, by omega⟩ := Fin.ext rfl
        have hr_eq : r = ⟨(⟨r.val, hr⟩ : Fin (T.card - 4)).val, by omega⟩ := Fin.ext rfl
        rw [hp_eq, hr_eq, he_mid, he_mid]
        exact hπL ⟨p.val, hp⟩ ⟨r.val, hr⟩ hpr
      · by_cases hrk : r.val = T.card - 4
        · have hp : p.val < T.card - 4 := by change p.val < r.val at hpr; omega
          have hp_eq : p = ⟨(⟨p.val, hp⟩ : Fin (T.card - 4)).val, by omega⟩ := Fin.ext rfl
          have he_r : e ⟨.inr ⟨.inl r⟩⟩ = k := by
            rw [show r = ⟨T.card - 4, by omega⟩ from Fin.ext hrk]; exact he_k
          rw [hp_eq, he_mid, he_r]
          obtain ⟨hmT, _, _, hmk, hml⟩ := hmid_ne ⟨p.val, hp⟩
          exact hmid_k _ hmT hmk hml
        · have hrl : r.val = T.card - 3 := by have := r.isLt; omega
          rw [show r = ⟨T.card - 3, by omega⟩ from Fin.ext hrl, he_l]
          by_cases hpk : p.val = T.card - 4
          · rw [show p = ⟨T.card - 4, by omega⟩ from Fin.ext hpk, he_k]; exact hklL
          · have hp : p.val < T.card - 4 := by change p.val < r.val at hpr; omega
            have hp_eq : p = ⟨(⟨p.val, hp⟩ : Fin (T.card - 4)).val, by omega⟩ := Fin.ext rfl
            rw [hp_eq, he_mid]
            obtain ⟨hmT, _, _, hmk, hml⟩ := hmid_ne ⟨p.val, hp⟩
            exact L.before_trans (hmid_k _ hmT hmk hml) hklL
    have hmid_before_U : ∀ (a0 : Fin (T.card - 4)) (u : α), u ∈ upperDist T →
        L.Before (π a0).1 u := by
      intro a0 u huU
      have hm := hmid_ne a0
      have hex : ∃ t ∈ ({(π a0).1, k, l} : Finset α), t < u := by
        by_contra hnone; push Not at hnone
        have hsub3 : ({(π a0).1, k, l} : Finset α) ⊆ omissionSet T u := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          have htT : t ∈ T := by rcases ht with rfl | rfl | rfl; exact hm.1; exact hk; exact hl
          refine mem_omissionSet.2 ⟨htT, ?_⟩
          by_contra hnc
          exact hnone t (by simp [ht]) (lt_of_mem_upperDist_not_mem_omission hT huU htT
            (fun h => hnc (mem_omissionSet.1 h).2))
        have hc3 : ({(π a0).1, k, l} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hkl]
          · simp [hm.2.2.2.1, hm.2.2.2.2]
        have hle' := (Finset.card_le_card hsub3).trans (hcaps.2 u huU)
        omega
      obtain ⟨t, ht3, htu⟩ := hex
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht3
      rcases ht3 with rfl | rfl | rfl
      · exact L.2 htu
      · exact L.before_trans (hmid_k _ hm.1 hm.2.2.2.1 hm.2.2.2.2) (L.2 htu)
      · exact L.before_trans
          (L.before_trans (hmid_k _ hm.1 hm.2.2.2.1 hm.2.2.2.2) hklL) (L.2 htu)
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩
    rcases va with ia | ⟨pa | xa⟩ <;> rcases vb with ib | ⟨pb | xb⟩
    · fin_cases ia <;> fin_cases ib <;> simp only [LT.lt, addSlot2Lt] at hab
      exact hijL
    · fin_cases ia
      · exact L.before_trans hijL (h0lt pb)
      · exact h0lt pb
    · have hmb : rbMark ≤ (⟨.inr xb⟩ : Q) := by fin_cases ia <;> exact hab
      have hxbU : xb.1 ∈ upperDist T := by
        rcases hmb with heq | hlt
        · cases heq
        · exact hlt.1
      have h0 : L.Before (e ⟨.inr rbMark⟩) xb.1 := by
        rw [show e ⟨.inr rbMark⟩ = (π ⟨0, by omega⟩).1 from he_mid ⟨0, by omega⟩]
        exact hmid_before_U ⟨0, by omega⟩ xb.1 hxbU
      rw [he_out]
      fin_cases ia
      · exact L.before_trans (L.before_trans hijL (h0lt ⟨0, by omega⟩)) h0
      · exact L.before_trans (h0lt ⟨0, by omega⟩) h0
    · exfalso; fin_cases ib <;> simp only [LT.lt, addSlot2Lt] at hab
      · obtain ⟨d, hd, hpd⟩ := hab
        rcases d with ⟨dp | dx⟩
        · simp [rbE] at hd
        · rcases hpd with heq | hlt
          · cases heq
          · have hdx : dx.1 ∈ lowerDist T := by
              simp only [rbE, Finset.mem_filter, Finset.mem_univ, true_and] at hd; exact hd.1
            exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) hdx hlt.1
      · obtain ⟨d, hd, hpd⟩ := hab
        rcases d with ⟨dp | dx⟩
        · simp [rbE] at hd
        · rcases hpd with heq | hlt
          · cases heq
          · have hdx : dx.1 ∈ lowerDist T := by
              rcases Finset.mem_union.1 hd with h | h <;>
                (simp only [rbE, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h.1)
            exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) hdx hlt.1
    · exact hslot_mono pa pb hab
    · rw [he_out]
      have hxbU : xb.1 ∈ upperDist T := hab.1
      rcases hab.2 with hle | ⟨heq, hkl_no⟩ | ⟨heq, hl_no⟩
      · have hp : pa.val < T.card - 4 := by omega
        have hp_eq : pa = ⟨(⟨pa.val, hp⟩ : Fin (T.card - 4)).val, by omega⟩ := Fin.ext rfl
        rw [hp_eq, he_mid]
        exact hmid_before_U ⟨pa.val, hp⟩ xb.1 hxbU
      · rw [show pa = ⟨T.card - 4, by omega⟩ from Fin.ext heq, he_k]
        by_cases hko : k ∈ omissionSet T xb.1
        · have hlo : l ∉ omissionSet T xb.1 := fun h => hkl_no ⟨hko, h⟩
          exact L.before_trans hklL (L.2 (lt_of_mem_upperDist_not_mem_omission hT hxbU hl hlo))
        · exact L.2 (lt_of_mem_upperDist_not_mem_omission hT hxbU hk hko)
      · rw [show pa = ⟨T.card - 3, by omega⟩ from Fin.ext heq, he_l]
        exact L.2 (lt_of_mem_upperDist_not_mem_omission hT hxbU hl hl_no)
    · rw [he_out]
      fin_cases ib
      · obtain ⟨d, hd, hxd⟩ := hab
        rcases d with ⟨dp | dx⟩
        · simp [rbE] at hd
        · simp only [rbE, Finset.mem_filter, Finset.mem_univ, true_and] at hd
          have hdi : dx.1 < i := lt_of_mem_lowerDist_not_mem_omission hT hd.1 hi hd.2
          have hxi : xa.1 < i := by
            rcases hxd with heq | hlt
            · cases heq; exact hdi
            · exact hlt.trans hdi
          exact L.2 hxi
      · obtain ⟨d, hd, hxd⟩ := hab
        rcases d with ⟨dp | dx⟩
        · simp [rbE] at hd
        · rcases Finset.mem_union.1 hd with hd1 | hd2
          · simp only [rbE, Finset.mem_filter, Finset.mem_univ, true_and] at hd1
            have hdi : dx.1 < i := lt_of_mem_lowerDist_not_mem_omission hT hd1.1 hi hd1.2
            have hxi : xa.1 < i := by
              rcases hxd with heq | hlt
              · cases heq; exact hdi
              · exact hlt.trans hdi
            exact L.before_trans (L.2 hxi) hijL
          · simp only [rbE, Finset.mem_filter, Finset.mem_univ, true_and] at hd2
            have hdj : dx.1 < j := lt_of_mem_lowerDist_not_mem_omission hT hd2.1 hj hd2.2
            have hxj : xa.1 < j := by
              rcases hxd with heq | hlt
              · cases heq; exact hdj
              · exact hlt.trans hdj
            exact L.2 hxj
    · rw [he_out]
      have hxaD : xa.1 ∈ lowerDist T := hab
      have h3lt : ∃ t ∈ ({i, j, (π ⟨0, by omega⟩).1} : Finset α), xa.1 < t := by
        by_contra hnone; push Not at hnone
        have hm0 := hmid_ne ⟨0, by omega⟩
        have hsub3 : ({i, j, (π ⟨0, by omega⟩).1} : Finset α) ⊆ omissionSet T xa.1 := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          have htT : t ∈ T := by rcases ht with rfl | rfl | rfl; exact hi; exact hj; exact hm0.1
          refine mem_omissionSet.2 ⟨htT, ?_⟩
          by_contra hnc
          exact hnone t (by simp [ht]) (lt_of_mem_lowerDist_not_mem_omission hT hxaD htT
            (fun h => hnc (mem_omissionSet.1 h).2))
        have hc3 : ({i, j, (π ⟨0, by omega⟩).1} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hm0.2.2.1.symm]
          · simp [hij, hm0.2.1.symm]
        have hle' := (Finset.card_le_card hsub3).trans (hcaps.1 xa.1 hxaD)
        omega
      obtain ⟨t, ht3, hxat⟩ := h3lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht3
      have hmark_eq : e ⟨.inr rbMark⟩ = (π ⟨0, by omega⟩).1 := he_mid ⟨0, by omega⟩
      have hj_m0 : L.Before j (π ⟨0, by omega⟩).1 := by
        have h := h0lt ⟨0, by omega⟩
        have hmk : e ⟨.inr ⟨.inl ⟨0, by omega⟩⟩⟩ = (π ⟨0, by omega⟩).1 := he_mid ⟨0, by omega⟩
        rwa [hmk] at h
      have hxa_m0 : L.Before xa.1 (e ⟨.inr rbMark⟩) := by
        rw [hmark_eq]
        rcases ht3 with rfl | rfl | rfl
        · exact L.before_trans (L.2 hxat) (L.before_trans hijL hj_m0)
        · exact L.before_trans (L.2 hxat) hj_m0
        · exact L.2 hxat
      by_cases hp0 : pb.val = 0
      · rw [show pb = ⟨0, by omega⟩ from Fin.ext hp0]; exact hxa_m0
      · exact L.before_trans hxa_m0 (hslot_mono ⟨0, by omega⟩ pb (by change 0 < pb.val; omega))
    · rw [he_out, he_out]; exact L.2 hab
  have hbwd_mono : ∀ L : LinExt S, ∀ x y : α, x < y → L.1 (e.symm x) < L.1 (e.symm y) := by
    intro L x y hxy
    have hlt_S : e.symm x < e.symm y := by
      have hx_e := e.apply_symm_apply x
      have hy_e := e.apply_symm_apply y
      rcases hx : e.symm x with ⟨vx⟩; rcases hy : e.symm y with ⟨vy⟩
      rw [hx] at hx_e; rw [hy] at hy_e
      have he_mem_T : ∀ s : S, (∀ z : {z : α // z ∉ T}, s ≠ ⟨.inr ⟨.inr z⟩⟩) → e s ∈ T := by
        intro s hs
        rcases s with ⟨v⟩
        rcases v with i2 | ⟨p | z⟩
        · fin_cases i2; exact hi; exact hj
        · by_cases hp : p.val < T.card - 4
          · have hp_eq : p = ⟨(⟨p.val, hp⟩ : Fin (T.card - 4)).val, by omega⟩ := Fin.ext rfl
            rw [hp_eq, he_mid]; exact (hmid_ne ⟨p.val, hp⟩).1
          · by_cases hpk : p.val = T.card - 4
            · rw [show p = ⟨T.card - 4, by omega⟩ from Fin.ext hpk, he_k]; exact hk
            · have hpl : p.val = T.card - 3 := by have := p.isLt; omega
              rw [show p = ⟨T.card - 3, by omega⟩ from Fin.ext hpl, he_l]; exact hl
        · exact False.elim (hs z rfl)
      rcases vx with ix | ⟨px | zx⟩ <;> rcases vy with iy | ⟨py | zy⟩
      · exfalso
        have hxT : x ∈ T := hx_e ▸ he_mem_T ⟨.inl ix⟩ (by intro z h; cases h)
        have hyT : y ∈ T := hy_e ▸ he_mem_T ⟨.inl iy⟩ (by intro z h; cases h)
        exact hT.not_le hxT hyT hxy.ne hxy.le
      · exfalso
        have hxT : x ∈ T := hx_e ▸ he_mem_T ⟨.inl ix⟩ (by intro z h; cases h)
        have hyT : y ∈ T := hy_e ▸ he_mem_T ⟨.inr ⟨.inl py⟩⟩ (by intro z h; cases h)
        exact hT.not_le hxT hyT hxy.ne hxy.le
      · have hxT : x ∈ T := hx_e ▸ he_mem_T ⟨.inl ix⟩ (by intro z h; cases h)
        have hyz : zy.1 = y := by simpa [he_out] using hy_e
        have hyU : zy.1 ∈ upperDist T :=
          mem_upperDist.2 ⟨zy.2, x, hxT, hyz.symm ▸ hxy⟩
        have hmark_lt : rightBaseLt (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
            (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) rbMark ⟨.inr zy⟩ :=
          ⟨hyU, Or.inl (Nat.zero_le _)⟩
        fin_cases ix <;> exact Or.inr hmark_lt
      · exfalso
        have hxT : x ∈ T := hx_e ▸ he_mem_T ⟨.inr ⟨.inl px⟩⟩ (by intro z h; cases h)
        have hyT : y ∈ T := hy_e ▸ he_mem_T ⟨.inl iy⟩ (by intro z h; cases h)
        exact hT.not_le hxT hyT hxy.ne hxy.le
      · exfalso
        have hxT : x ∈ T := hx_e ▸ he_mem_T ⟨.inr ⟨.inl px⟩⟩ (by intro z h; cases h)
        have hyT : y ∈ T := hy_e ▸ he_mem_T ⟨.inr ⟨.inl py⟩⟩ (by intro z h; cases h)
        exact hT.not_le hxT hyT hxy.ne hxy.le
      · have hxT : x ∈ T := hx_e ▸ he_mem_T ⟨.inr ⟨.inl px⟩⟩ (by intro z h; cases h)
        have hyz : zy.1 = y := by simpa [he_out] using hy_e
        have hyU : zy.1 ∈ upperDist T := mem_upperDist.2 ⟨zy.2, x, hxT, hyz.symm ▸ hxy⟩
        refine ⟨hyU, ?_⟩
        by_cases hpx : px.val ≤ T.card - 5
        · exact Or.inl hpx
        · by_cases hpk : px.val = T.card - 4
          · refine Or.inr (Or.inl ⟨hpk, fun hboth => ?_⟩)
            have hkx : x = k := by
              rw [← hx_e, show px = ⟨T.card - 4, by omega⟩ from Fin.ext hpk]; exact he_k
            have hku : k < zy.1 := by rw [hyz, ← hkx]; exact hxy
            exact (mem_omissionSet.1 hboth.1).2.2 hku.le
          · have hpl : px.val = T.card - 3 := by have := px.isLt; omega
            refine Or.inr (Or.inr ⟨hpl, fun hlo => ?_⟩)
            have hlx : x = l := by
              rw [← hx_e, show px = ⟨T.card - 3, by omega⟩ from Fin.ext hpl]; exact he_l
            have hlu : l < zy.1 := by rw [hyz, ← hlx]; exact hxy
            exact (mem_omissionSet.1 hlo).2.2 hlu.le
      · have hyT : y ∈ T := hy_e ▸ he_mem_T ⟨.inl iy⟩ (by intro z h; cases h)
        have hxz : zx.1 = x := by simpa [he_out] using hx_e
        have hxD : zx.1 ∈ lowerDist T := mem_lowerDist.2 ⟨zx.2, y, hyT, hxz.symm ▸ hxy⟩
        fin_cases iy
        · have hyi : y = i := by rw [← hy_e]; exact he_0
          have hno : i ∉ omissionSet T zx.1 := fun h =>
            (mem_omissionSet.1 h).2.1 (by rw [hxz, ← hyi]; exact hxy.le)
          exact ⟨⟨.inr zx⟩, by simp [rbE, hxD, hno], le_rfl⟩
        · have hyj : y = j := by rw [← hy_e]; exact he_1
          have hno : j ∉ omissionSet T zx.1 := fun h =>
            (mem_omissionSet.1 h).2.1 (by rw [hxz, ← hyj]; exact hxy.le)
          exact ⟨⟨.inr zx⟩, Finset.mem_union_right _ (by simp [rbE, hxD, hno]), le_rfl⟩
      · have hyT : y ∈ T := hy_e ▸ he_mem_T ⟨.inr ⟨.inl py⟩⟩ (by intro z h; cases h)
        have hxz : zx.1 = x := by simpa [he_out] using hx_e
        exact mem_lowerDist.2 ⟨zx.2, y, hyT, hxz.symm ▸ hxy⟩
      · have hxz : zx.1 = x := by simpa [he_out] using hx_e
        have hyz : zy.1 = y := by simpa [he_out] using hy_e
        change zx.1 < zy.1
        rw [hxz, hyz]; exact hxy
    exact L.2 hlt_S
  have hcard_eq : Fintype.card α = Fintype.card S := (Fintype.card_congr e).symm
  let toF : {L : LinExt α // HasFullMidOrd T i j k l π L} → LinExt S := fun L =>
    ⟨(e.trans L.1.1).trans (finCongr hcard_eq), fun a b hab => by
      change (L.1.1 (e a)).val < (L.1.1 (e b)).val
      exact hfwd L.1 L.2 a b hab⟩
  let invF : LinExt S → {L : LinExt α // HasFullMidOrd T i j k l π L} := fun L =>
    let L' : LinExt α := ⟨(e.symm.trans L.1).trans (finCongr hcard_eq.symm), fun x y hxy => by
      change (L.1 (e.symm x)).val < (L.1 (e.symm y)).val
      exact hbwd_mono L x y hxy⟩
    have hBef : ∀ a b : S, a < b → L'.Before (e a) (e b) := by
      intro a b hab
      change (L.1 (e.symm (e a))).val < (L.1 (e.symm (e b))).val
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact L.2 hab
    have hord' : HasFullMidOrd T i j k l π L' := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [he_0, he_1] using hBef ⟨.inl 0⟩ ⟨.inl 1⟩ trivial
      · simpa [he_k, he_l] using hBef ⟨.inr ⟨.inl ⟨T.card - 4, by omega⟩⟩⟩
          ⟨.inr ⟨.inl ⟨T.card - 3, by omega⟩⟩⟩ (by change T.card - 4 < T.card - 3; omega)
      · intro t ht hti htj
        by_cases htk : t = k
        · rw [htk]
          simpa [he_1, he_k] using hBef ⟨.inl 1⟩ ⟨.inr ⟨.inl ⟨T.card - 4, by omega⟩⟩⟩
            (Or.inr (by change (0 : ℕ) < T.card - 4; omega))
        · by_cases htl : t = l
          · rw [htl]
            simpa [he_1, he_l] using hBef ⟨.inl 1⟩ ⟨.inr ⟨.inl ⟨T.card - 3, by omega⟩⟩⟩
              (Or.inr (by change (0 : ℕ) < T.card - 3; omega))
          · have htm : t ∈ midSet T i j k l := by
              simp only [midSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨ht, by tauto⟩
            let a := π.symm ⟨t, htm⟩
            have hta : (π a).1 = t := congrArg Subtype.val (π.apply_symm_apply ⟨t, htm⟩)
            rw [← hta, ← he_mid a]
            have hle : rbMark ≤ (⟨.inl ⟨a.val, by omega⟩⟩ : Q) := by
              by_cases ha0 : a.val = 0
              · exact Or.inl (RightBase.ext (congrArg Sum.inl (Fin.ext ha0.symm)))
              · exact Or.inr (by change 0 < a.val; omega)
            simpa [he_1] using hBef ⟨.inl 1⟩ ⟨.inr ⟨.inl ⟨a.val, by omega⟩⟩⟩ hle
      · intro t ht htk htl
        by_cases hti : t = i
        · rw [hti]
          simpa [he_0, he_k] using hBef ⟨.inl 0⟩ ⟨.inr ⟨.inl ⟨T.card - 4, by omega⟩⟩⟩
            (Or.inr (by change (0 : ℕ) < T.card - 4; omega))
        · by_cases htj : t = j
          · rw [htj]
            simpa [he_1, he_k] using hBef ⟨.inl 1⟩ ⟨.inr ⟨.inl ⟨T.card - 4, by omega⟩⟩⟩
              (Or.inr (by change (0 : ℕ) < T.card - 4; omega))
          · have htm : t ∈ midSet T i j k l := by
              simp only [midSet, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨ht, by tauto⟩
            let a := π.symm ⟨t, htm⟩
            have hta : (π a).1 = t := congrArg Subtype.val (π.apply_symm_apply ⟨t, htm⟩)
            rw [← hta, ← he_mid a]
            simpa [he_k] using hBef ⟨.inr ⟨.inl ⟨a.val, by omega⟩⟩⟩
              ⟨.inr ⟨.inl ⟨T.card - 4, by omega⟩⟩⟩ (by change a.val < T.card - 4; exact a.isLt)
      · intro a b hab
        rw [← he_mid a, ← he_mid b]
        exact hBef ⟨.inr ⟨.inl ⟨a.val, by omega⟩⟩⟩ ⟨.inr ⟨.inl ⟨b.val, by omega⟩⟩⟩ hab
    ⟨L', hord'⟩
  refine Nat.card_congr
    { toFun := toF
      invFun := invF
      left_inv := fun L => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1.1 (e (e.symm x))).val = (L.1.1 x).val
        rw [e.apply_symm_apply]
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (e.symm (e x))).val = (L.1 x).val
        rw [e.symm_apply_apply] }

/-- **Exact Endpoint-Tuple Marked-Gap Representation**:
`endCount T i j k l` equals `(|T| - 4)! * (|Q| + 2) * (|Q| + 1) * |LinExt Q|` times
`E_Q[G_i H_ij - H_ij^2 / 2]`. -/
theorem endCount_eq_marked_gap {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l)
    {i j : α} (hi : i ∈ T) (hj : j ∈ T)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    let Q := RightBase T hT hcaps hcard k l hk hl hkl
    (endCount T i j k l : ℝ) =
      ((T.card - 4).factorial : ℝ) *
      ((Fintype.card Q + 2 : ℕ) : ℝ) * ((Fintype.card Q + 1 : ℕ) : ℝ) *
      (Nat.card (LinExt Q) : ℝ) *
      polyExpect (fun x : Q → ℝ =>
        gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE j) x -
        gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) := by
  classical
  intro Q
  let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
  have hpart : endCount T i j k l =
      (T.card - 4).factorial *
      Nat.card (LinExt (AddSlot2 Q rbMark (rbE i) (rbE i ∪ rbE j)
        Finset.subset_union_left (fun d hd => by
          rcases Finset.mem_union.1 hd with h | h
          · exact rbE_lt_mark i d h
          · exact rbE_lt_mark j d h))) := by
    let P := Fin (T.card - 4) ≃ midSet T i j k l
    have hcardP : Fintype.card P = (T.card - 4).factorial := by
      have hcm : Fintype.card (midSet T i j k l) = T.card - 4 := by
        rw [Fintype.card_coe]; exact card_midSet hi hj hk hl hij hik hil hjk hjl hkl
      have heq : P ≃ Equiv.Perm (Fin (T.card - 4)) :=
        Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hcm)
      rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]
    let eSig : {L : LinExt α // HasEndTuple T L i j k l} ≃
        Σ π : P, {L : LinExt α // HasFullMidOrd T i j k l π L} :=
      { toFun := fun L =>
          let h := (hasEndTuple_iff_exists_unique_mid hi hj hk hl hij hik hil hjk hjl hkl L.1).1 L.2
          ⟨Classical.choose h, ⟨L.1, (Classical.choose_spec h).1⟩⟩
        invFun := fun p => ⟨p.2.1, p.2.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨π, L⟩ => by
          have h := (hasEndTuple_iff_exists_unique_mid hi hj hk hl hij hik hil hjk hjl hkl L.1).1
            L.2.1
          have hπ : Classical.choose h = π := ((Classical.choose_spec h).2 π L.2).symm
          refine Sigma.ext hπ ?_
          exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hπ])).2 rfl }
    unfold endCount
    rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst : ∀ π : P,
        Fintype.card {L : LinExt α // HasFullMidOrd T i j k l π L} =
        Nat.card (LinExt (AddSlot2 Q rbMark (rbE i) (rbE i ∪ rbE j)
          Finset.subset_union_left (fun d hd => by
            rcases Finset.mem_union.1 hd with h | h
            · exact rbE_lt_mark i d h
            · exact rbE_lt_mark j d h))) := by
      intro π
      rw [← Nat.card_eq_fintype_card]
      exact card_hasFullMidOrd_eq_addSlot2 hT hcaps hcard hk hl hkl hi hj hij hik hil hjk hjl π
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, hcardP, smul_eq_mul]
  rw [hpart, Nat.cast_mul, card_linExt_addSlot2]
  ring

end FixedMidBijection

section ActualNineMarkedConstraints

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Common positive normalization factor relating `orderPolytope (RightBase ...)` expectations to
observable probabilities `endProb T i j k l`. -/
noncomputable def rbNormFactor (T : Finset α) (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    (k l : α) (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) : ℝ :=
  let Q := RightBase T hT hcaps hcard k l hk hl hkl
  ((T.card - 4).factorial : ℝ) *
    ((Fintype.card Q + 2 : ℕ) : ℝ) * ((Fintype.card Q + 1 : ℕ) : ℝ) *
    (Nat.card (LinExt Q) : ℝ) / (Nat.card (LinExt α) : ℝ)

lemma rbNormFactor_pos {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) :
    0 < rbNormFactor T hT hcaps hcard k l hk hl hkl := by
  unfold rbNormFactor
  have h1 : (0 : ℝ) < ((T.card - 4).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < (Nat.card (LinExt (RightBase T hT hcaps hcard k l hk hl hkl)) : ℝ) := by
    exact_mod_cast card_linExt_pos (α := RightBase T hT hcaps hcard k l hk hl hkl)
  have h3 : (0 : ℝ) < (Nat.card (LinExt α) : ℝ) := by
    exact_mod_cast card_linExt_pos (α := α)
  positivity

/-- Synthetic neither-left-excursion probability `C` for fixed right pair `(k, l)`. -/
noncomputable def synthC (T : Finset α) (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    (k l : α) (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) : ℝ :=
  rbNormFactor T hT hcaps hcard k l hk hl hkl *
    (polyExpect (fun x : RightBase T hT hcaps hcard k l hk hl hkl → ℝ =>
      gap rbMark rbD x ^ 2) / 2)

/-- Synthetic first-only-excursion probability `B_i` for first label `i` and right `(k, l)`. -/
noncomputable def synthB (T : Finset α) (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    (k l : α) (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) (i : α) : ℝ :=
  rbNormFactor T hT hcaps hcard k l hk hl hkl *
    polyExpect (fun x : RightBase T hT hcaps hcard k l hk hl hkl → ℝ =>
      gap rbMark (rbE i) x * gap rbMark rbD x - gap rbMark rbD x ^ 2 / 2)

lemma endProb_eq_norm_mul {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l)
    {i j : α} (hi : i ∈ T) (hj : j ∈ T)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    endProb T i j k l =
      rbNormFactor T hT hcaps hcard k l hk hl hkl *
        polyExpect (fun x : RightBase T hT hcaps hcard k l hk hl hkl → ℝ =>
          gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE j) x -
          gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) := by
  rw [endProb_eq_div, endCount_eq_marked_gap hT hcaps hcard hk hl hkl hi hj hij hik hil hjk hjl]
  unfold rbNormFactor; ring

lemma synthC_nonneg {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) :
    0 ≤ synthC T hT hcaps hcard k l hk hl hkl := by
  unfold synthC
  refine mul_nonneg (rbNormFactor_pos hT hcaps hcard hk hl hkl).le (div_nonneg ?_ (by norm_num))
  unfold polyExpect
  exact div_nonneg (setIntegral_nonneg measurableSet_orderPolytope fun _ _ => sq_nonneg _)
    volume_orderPolytope_toReal_pos.le

lemma synthC_le_synthB {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l) (i : α) :
    synthC T hT hcaps hcard k l hk hl hkl ≤ synthB T hT hcaps hcard k l hk hl hkl i := by
  unfold synthC synthB
  refine mul_le_mul_of_nonneg_left ?_ (rbNormFactor_pos hT hcaps hcard hk hl hkl).le
  let Q := RightBase T hT hcaps hcard k l hk hl hkl
  unfold polyExpect
  rw [div_div, mul_comm (volume (orderPolytope Q)).toReal 2, ← div_div, ← integral_div]
  refine div_le_div_of_nonneg_right ?_ volume_orderPolytope_toReal_pos.le
  have h1 : IntegrableOn (fun x : Q → ℝ => gap rbMark rbD x ^ 2 / 2) (orderPolytope Q) volume :=
    (((continuous_gap rbMark rbD).pow 2).div_const 2).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h2 : IntegrableOn (fun x : Q → ℝ =>
      gap rbMark (rbE i) x * gap rbMark rbD x - gap rbMark rbD x ^ 2 / 2)
      (orderPolytope Q) volume :=
    (((continuous_gap rbMark (rbE i)).mul (continuous_gap rbMark rbD)).sub
      (((continuous_gap rbMark rbD).pow 2).div_const 2)).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  refine setIntegral_mono_on h1 h2 measurableSet_orderPolytope fun x hx => ?_
  have hle : gap rbMark rbD x ≤ gap rbMark (rbE i) x := gap_antitone (rbE_subset_rbD i) hx
  have hnn : 0 ≤ gap rbMark rbD x := gap_nonneg (fun d hd => (rbD_lt_mark d hd).le) hx
  nlinarith

lemma synthB_le_endProb {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l)
    {i r : α} (hi : i ∈ T) (hr : r ∈ T)
    (hir : i ≠ r) (hik : i ≠ k) (hil : i ≠ l) (hrk : r ≠ k) (hrl : r ≠ l) :
    synthB T hT hcaps hcard k l hk hl hkl i ≤ endProb T i r k l := by
  rw [endProb_eq_norm_mul hT hcaps hcard hk hl hkl hi hr hir hik hil hrk hrl]
  unfold synthB
  refine mul_le_mul_of_nonneg_left ?_ (rbNormFactor_pos hT hcaps hcard hk hl hkl).le
  let Q := RightBase T hT hcaps hcard k l hk hl hkl
  unfold polyExpect
  refine div_le_div_of_nonneg_right ?_ volume_orderPolytope_toReal_pos.le
  have h1 : IntegrableOn (fun x : Q → ℝ =>
      gap rbMark (rbE i) x * gap rbMark rbD x - gap rbMark rbD x ^ 2 / 2)
      (orderPolytope Q) volume :=
    (((continuous_gap rbMark (rbE i)).mul (continuous_gap rbMark rbD)).sub
      (((continuous_gap rbMark rbD).pow 2).div_const 2)).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h2 : IntegrableOn (fun x : Q → ℝ =>
      gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE r) x -
      gap rbMark (rbE i ∪ rbE r) x ^ 2 / 2)
      (orderPolytope Q) volume :=
    ((((continuous_gap rbMark (rbE i)).mul (continuous_gap rbMark (rbE i ∪ rbE r))).sub
      (((continuous_gap rbMark (rbE i ∪ rbE r)).pow 2).div_const 2)).continuousOn
        |>.integrableOn_compact isCompact_orderPolytope)
  refine setIntegral_mono_on h1 h2 measurableSet_orderPolytope fun x hx => ?_
  have hsubD : (rbE i ∪ rbE r : Finset Q) ⊆ rbD :=
    Finset.union_subset (rbE_subset_rbD i) (rbE_subset_rbD r)
  have hBH : gap rbMark rbD x ≤ gap rbMark (rbE i ∪ rbE r) x := gap_antitone hsubD hx
  have hHG : gap rbMark (rbE i ∪ rbE r) x ≤ gap rbMark (rbE i) x :=
    gap_antitone Finset.subset_union_left hx
  nlinarith

/-- **Second-Slot Competition (Synthetic Form)**:
`(W_{ij} - B_i) * (W_{ih} - B_i) ≤ B_i^2` for distinct `j, h ∈ T \ {i, k, l}`. -/
theorem second_slot_competition_synth {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l)
    {i j h : α} (hi : i ∈ T) (hj : j ∈ T) (hh : h ∈ T)
    (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hhk : h ≠ k) (hhl : h ≠ l) :
    let Bi := synthB T hT hcaps hcard k l hk hl hkl i
    (endProb T i j k l - Bi) * (endProb T i h k l - Bi) ≤ Bi ^ 2 := by
  intro Bi
  let Q := RightBase T hT hcaps hcard k l hk hl hkl
  have hun : (rbE (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
      (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) i ∪ rbE j) ∪
      (rbE i ∪ rbE h) = rbD := by
    have h1 : (rbE (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
        (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) i ∪ rbE j) ∪
        (rbE i ∪ rbE h) = rbE i ∪ rbE j ∪ rbE h := by
      ext q; simp only [Finset.mem_union]; tauto
    rw [h1, rbE_union_three_eq_rbD hij hih hjh]
  have hcomp := marked_gap_addSlot2_competition (Q := Q) rbMark
    (rbE i) (rbE i ∪ rbE j) (rbE i ∪ rbE h)
    Finset.subset_union_left Finset.subset_union_left
    (fun d hd => by
      rcases Finset.mem_union.1 hd with h1 | h2
      · exact rbE_lt_mark i d h1
      · exact rbE_lt_mark j d h2)
    (fun d hd => by
      rcases Finset.mem_union.1 hd with h1 | h2
      · exact rbE_lt_mark i d h1
      · exact rbE_lt_mark h d h2)
  dsimp only at hcomp
  rw [hun] at hcomp
  rw [endProb_eq_norm_mul hT hcaps hcard hk hl hkl hi hj hij hik hil hjk hjl,
      endProb_eq_norm_mul hT hcaps hcard hk hl hkl hi hh hih hik hil hhk hhl]
  dsimp only [Bi, synthB]
  generalize rbNormFactor T hT hcaps hcard k l hk hl hkl = c
  generalize polyExpect (fun x : Q → ℝ =>
    gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE j) x -
    gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) = wj at hcomp ⊢
  generalize polyExpect (fun x : Q → ℝ =>
    gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE h) x -
    gap rbMark (rbE i ∪ rbE h) x ^ 2 / 2) = wh at hcomp ⊢
  generalize polyExpect (fun x : Q → ℝ =>
    gap rbMark (rbE i) x * gap rbMark rbD x - gap rbMark rbD x ^ 2 / 2) = wb at hcomp ⊢
  have hmul := mul_le_mul_of_nonneg_left hcomp (sq_nonneg c)
  nlinarith only [hmul]

/-- **Observable Second-Slot Competition**: for any distinct `j, h ∈ T \ {i, k, l}` and any
`r ∈ T \ {i, k, l}`, `W_{ij} * W_{ih} ≤ W_{ir} * (W_{ij} + W_{ih})`. -/
theorem second_slot_competition {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l)
    {i j h r : α} (hi : i ∈ T) (hj : j ∈ T) (hh : h ∈ T) (hr : r ∈ T)
    (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h) (hir : i ≠ r)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hhk : h ≠ k) (hhl : h ≠ l) (hrk : r ≠ k) (hrl : r ≠ l) :
    endProb T i j k l * endProb T i h k l ≤
      endProb T i r k l * (endProb T i j k l + endProb T i h k l) := by
  have hs := second_slot_competition_synth hT hcaps hcard hk hl hkl
    hi hj hh hij hih hjh hik hil hjk hjl hhk hhl
  have hb := synthB_le_endProb hT hcaps hcard hk hl hkl hi hr hir hik hil hrk hrl
  have hnn : 0 ≤ endProb T i j k l + endProb T i h k l :=
    add_nonneg (prob_nonneg _) (prob_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hb hnn
  nlinarith only [hs, hmul]

/-- **Reverse-Order Moment Bound**:
`W_{ij}^2 * C ≤ 4 * (C + B_i)^2 * W_{ji}` for all distinct `i, j ∈ T \ {k, l}`. -/
theorem reverse_moment_bound {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l)
    {i j : α} (hi : i ∈ T) (hj : j ∈ T)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    let C := synthC T hT hcaps hcard k l hk hl hkl
    let Bi := synthB T hT hcaps hcard k l hk hl hkl i
    endProb T i j k l ^ 2 * C ≤ 4 * (C + Bi) ^ 2 * endProb T j i k l := by
  intro C Bi
  let Q := RightBase T hT hcaps hcard k l hk hl hkl
  have hrev := marked_gap_reverse_moment (Q := Q) rbMark (rbE i) (rbE j) rbD
    (rbE_lt_mark i) (rbE_lt_mark j) rbD_lt_mark
  have hun_comm : (rbE (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
      (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) i ∪ rbE j) = rbE j ∪ rbE i :=
    Finset.union_comm _ _
  have hsum_gb :
      polyExpect (fun x : Q → ℝ => gap rbMark rbD x ^ 2) / 2 +
      polyExpect (fun x : Q → ℝ =>
        gap rbMark (rbE i) x * gap rbMark rbD x - gap rbMark rbD x ^ 2 / 2) =
      polyExpect (fun x : Q → ℝ => gap rbMark (rbE i) x * gap rbMark rbD x) := by
    unfold polyExpect
    rw [div_div, mul_comm (volume (orderPolytope Q)).toReal 2, ← div_div, ← integral_div,
        ← add_div]
    congr 1
    have h1 : IntegrableOn (fun x : Q → ℝ => gap rbMark rbD x ^ 2 / 2)
        (orderPolytope Q) volume :=
      (((continuous_gap rbMark rbD).pow 2).div_const 2).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have h2 : IntegrableOn (fun x : Q → ℝ =>
        gap rbMark (rbE i) x * gap rbMark rbD x - gap rbMark rbD x ^ 2 / 2)
        (orderPolytope Q) volume :=
      (((continuous_gap rbMark (rbE i)).mul (continuous_gap rbMark rbD)).sub
        (((continuous_gap rbMark rbD).pow 2).div_const 2)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_orderPolytope fun x _ => by ring
  rw [endProb_eq_norm_mul hT hcaps hcard hk hl hkl hi hj hij hik hil hjk hjl,
      endProb_eq_norm_mul hT hcaps hcard hk hl hkl hj hi hij.symm hjk hjl hik hil, ← hun_comm]
  dsimp only [C, Bi, synthC, synthB]
  dsimp only at hrev
  have hc_pos := rbNormFactor_pos hT hcaps hcard hk hl hkl
  generalize rbNormFactor T hT hcaps hcard k l hk hl hkl = c at hc_pos ⊢
  generalize polyExpect (fun x : Q → ℝ =>
    gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE j) x -
    gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) = wij at hrev ⊢
  generalize polyExpect (fun x : Q → ℝ =>
    gap rbMark (rbE j) x * gap rbMark (rbE i ∪ rbE j) x -
    gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) = wji at hrev ⊢
  generalize polyExpect (fun x : Q → ℝ => gap rbMark rbD x ^ 2) / 2 = cc at hrev hsum_gb ⊢
  generalize polyExpect (fun x : Q → ℝ =>
    gap rbMark (rbE i) x * gap rbMark rbD x - gap rbMark rbD x ^ 2 / 2) = bb at hsum_gb ⊢
  generalize polyExpect (fun x : Q → ℝ =>
    gap rbMark (rbE i) x * gap rbMark rbD x) = gb at hrev hsum_gb
  have hmul := mul_le_mul_of_nonneg_left hrev (pow_nonneg hc_pos.le 3)
  have hadd : c * cc + c * bb = c * gb := by rw [← mul_add, hsum_gb]
  rw [hadd]
  nlinarith only [hmul]

/-- **Heavy-First Budget (≤ 2)**: for fixed right pair `(k, l)` and any three distinct first labels
`i₁, i₂, i₃ ∈ T \ {k, l}` with any respective second choices `j₁, j₂, j₃`, it is impossible that
all three satisfy `18 * C < endProb T i_r j_r k l`. -/
theorem heavy_first_budget_le_two {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hcard : 5 ≤ T.card)
    {k l : α} (hk : k ∈ T) (hl : l ∈ T) (hkl : k ≠ l)
    {i₁ i₂ i₃ j₁ j₂ j₃ : α}
    (hi₁ : i₁ ∈ T) (hi₂ : i₂ ∈ T) (hi₃ : i₃ ∈ T)
    (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hj₃ : j₃ ∈ T)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂) (hij₃ : i₃ ≠ j₃)
    (hi₁k : i₁ ≠ k) (hi₁l : i₁ ≠ l) (hi₂k : i₂ ≠ k) (hi₂l : i₂ ≠ l)
    (hi₃k : i₃ ≠ k) (hi₃l : i₃ ≠ l)
    (hj₁k : j₁ ≠ k) (hj₁l : j₁ ≠ l) (hj₂k : j₂ ≠ k) (hj₂l : j₂ ≠ l)
    (hj₃k : j₃ ≠ k) (hj₃l : j₃ ≠ l) :
    let C := synthC T hT hcaps hcard k l hk hl hkl
    ¬ (18 * C < endProb T i₁ j₁ k l ∧
       18 * C < endProb T i₂ j₂ k l ∧
       18 * C < endProb T i₃ j₃ k l) := by
  intro C ⟨hW₁, hW₂, hW₃⟩
  let Q := RightBase T hT hcaps hcard k l hk hl hkl
  let ν : ℝ := polyExpect (gap rbMark (rbD (T := T) (hT := hT) (hcaps := hcaps)
    (hcard := hcard) (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl)))
  let μ (i : α) : ℝ := polyExpect (gap rbMark (rbE (T := T) (hT := hT) (hcaps := hcaps)
    (hcard := hcard) (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) i))
  have hν_pos : 0 < ν := by
    have := polyExpect_gap_rpow_pos (r := 1) (by norm_num) rbMark
      (rbD (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
        (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl)) rbD_lt_mark
    simpa [ν, Real.rpow_one] using this
  have hμ_pos : ∀ i : α, 0 < μ i := fun i => by
    have := polyExpect_gap_rpow_pos (r := 1) (by norm_num) rbMark
      (rbE (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
        (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) i) (rbE_lt_mark i)
    simpa [μ, Real.rpow_one] using this
  have hC_ge : ν ^ 2 ≤ 2 * (polyExpect (fun x : Q → ℝ => gap rbMark rbD x ^ 2) / 2) := by
    have hcs := polyExpect_cauchy_sq (Q := Q) (continuous_gap rbMark rbD) continuous_const
      (g := fun _ => (1 : ℝ))
    have h1 : polyExpect (fun _ : Q → ℝ => (1 : ℝ) ^ 2) = 1 := by
      unfold polyExpect
      simp [Measure.real, div_self volume_orderPolytope_toReal_pos.ne']
    have hmul : polyExpect (fun x : Q → ℝ => gap rbMark rbD x * 1) = ν := by
      simp [ν]
    rw [hmul, h1, mul_one] at hcs
    linarith
  have hW_le_sq : ∀ {i j : α},
      polyExpect (fun x : Q → ℝ =>
        gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE j) x -
        gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) ≤ μ i ^ 2 := by
    intro i j
    have hle1 : polyExpect (fun x : Q → ℝ =>
        gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE j) x -
        gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) ≤
        polyExpect (fun x : Q → ℝ => gap rbMark (rbE i) x ^ 2) / 2 := by
      unfold polyExpect
      conv_rhs =>
        rw [div_div, mul_comm (volume (orderPolytope Q)).toReal 2, ← div_div, ← integral_div]
      refine div_le_div_of_nonneg_right ?_ volume_orderPolytope_toReal_pos.le
      have hi1 : IntegrableOn (fun x : Q → ℝ =>
          gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE j) x -
          gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) (orderPolytope Q) volume :=
        ((((continuous_gap rbMark (rbE i)).mul (continuous_gap rbMark (rbE i ∪ rbE j))).sub
          (((continuous_gap rbMark (rbE i ∪ rbE j)).pow 2).div_const 2)).continuousOn
            |>.integrableOn_compact isCompact_orderPolytope)
      have hi2 : IntegrableOn (fun x : Q → ℝ => gap rbMark (rbE i) x ^ 2 / 2)
          (orderPolytope Q) volume :=
        (((continuous_gap rbMark (rbE i)).pow 2).div_const 2).continuousOn.integrableOn_compact
          isCompact_orderPolytope
      refine setIntegral_mono_on hi1 hi2 measurableSet_orderPolytope fun x _ => ?_
      nlinarith [sq_nonneg (gap rbMark (rbE i) x - gap rbMark (rbE i ∪ rbE j) x)]
    have hsq2 := marked_gap_sq_le_two_sq_mean (Q := Q) rbMark (rbE i) (rbE_lt_mark i)
    linarith
  have h3gt : ∀ {i j : α} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j)
      (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l),
      18 * C < endProb T i j k l → 3 * ν < μ i := by
    intro i j hi hj hij hik hil hjk hjl hlt
    rw [endProb_eq_norm_mul hT hcaps hcard hk hl hkl hi hj hij hik hil hjk hjl] at hlt
    dsimp only [C, synthC] at hlt
    have hlt' : 18 * (polyExpect (fun x : Q → ℝ => gap rbMark rbD x ^ 2) / 2) <
        polyExpect (fun x : Q → ℝ =>
          gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE j) x -
          gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) := by
      have hc := rbNormFactor_pos hT hcaps hcard hk hl hkl
      have h1 : rbNormFactor T hT hcaps hcard k l hk hl hkl *
          (18 * (polyExpect (fun x : Q → ℝ => gap rbMark rbD x ^ 2) / 2)) <
          rbNormFactor T hT hcaps hcard k l hk hl hkl *
          polyExpect (fun x : Q → ℝ =>
            gap rbMark (rbE i) x * gap rbMark (rbE i ∪ rbE j) x -
            gap rbMark (rbE i ∪ rbE j) x ^ 2 / 2) := by linarith
      exact lt_of_mul_lt_mul_left h1 hc.le
    have hsq := hW_le_sq (i := i) (j := j)
    by_contra hle; push Not at hle
    have h0 := mul_nonneg (sub_nonneg.2 hle) (add_nonneg (by positivity : 0 ≤ 3 * ν) (hμ_pos i).le)
    nlinarith only [h0, hsq, hC_ge, hlt']
  have hm1 : 3 * ν < μ i₁ := h3gt hi₁ hj₁ hij₁ hi₁k hi₁l hj₁k hj₁l hW₁
  have hm2 : 3 * ν < μ i₂ := h3gt hi₂ hj₂ hij₂ hi₂k hi₂l hj₂k hj₂l hW₂
  have hm3 : 3 * ν < μ i₃ := h3gt hi₃ hj₃ hij₃ hi₃k hi₃l hj₃k hj₃l hW₃
  have hharm := marked_gap_rank1_harmonic (Q := Q) (k := 3) (by norm_num) rbMark
    (fun r : Fin 3 => if r = 0 then rbE i₁ else if r = 1 then rbE i₂ else rbE i₃)
    (fun r => by fin_cases r; exact rbE_lt_mark i₁; exact rbE_lt_mark i₂; exact rbE_lt_mark i₃)
  have hbi : (Finset.univ.biUnion fun r : Fin 3 =>
      if r = 0 then rbE (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
        (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) i₁
      else if r = 1 then rbE i₂ else rbE i₃) = rbD := by
    rw [← rbE_union_three_eq_rbD (T := T) (hT := hT) (hcaps := hcaps) (hcard := hcard)
      (k := k) (l := l) (hk := hk) (hl := hl) (hkl := hkl) h12 h13 h23]
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨r, hr⟩
      fin_cases r
      · exact Or.inl (Or.inl (by simpa using hr))
      · exact Or.inl (Or.inr (by simpa using hr))
      · exact Or.inr (by simpa using hr)
    · rintro ((h1 | h2) | h3)
      · exact ⟨0, by simpa using h1⟩
      · exact ⟨1, by simpa using h2⟩
      · exact ⟨2, by simpa using h3⟩
  rw [hbi, Fin.sum_univ_three] at hharm
  simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    Fin.reduceEq] at hharm
  have hsum_pos : 0 < (μ i₁)⁻¹ + (μ i₂)⁻¹ + (μ i₃)⁻¹ := by
    have := hμ_pos i₁; have := hμ_pos i₂; have := hμ_pos i₃; positivity
  have hinv_le : 1 ≤ ν * ((μ i₁)⁻¹ + (μ i₂)⁻¹ + (μ i₃)⁻¹) := by
    have := mul_le_mul_of_nonneg_right hharm hsum_pos.le
    rwa [inv_mul_cancel₀ hsum_pos.ne'] at this
  have hinv1 : (μ i₁)⁻¹ < (3 * ν)⁻¹ := inv_strictAnti₀ (by positivity) hm1
  have hinv2 : (μ i₂)⁻¹ < (3 * ν)⁻¹ := inv_strictAnti₀ (by positivity) hm2
  have hinv3 : (μ i₃)⁻¹ < (3 * ν)⁻¹ := inv_strictAnti₀ (by positivity) hm3
  have hlt_sum : (μ i₁)⁻¹ + (μ i₂)⁻¹ + (μ i₃)⁻¹ < ν⁻¹ := by
    have h3eq : (3 * ν)⁻¹ + (3 * ν)⁻¹ + (3 * ν)⁻¹ = ν⁻¹ := by
      field_simp [hν_pos.ne']; ring
    linarith
  have hlt1 : ν * ((μ i₁)⁻¹ + (μ i₂)⁻¹ + (μ i₃)⁻¹) < 1 := by
    have := mul_lt_mul_of_pos_left hlt_sum hν_pos
    rwa [mul_inv_cancel₀ hν_pos.ne'] at this
  linarith

end ActualNineMarkedConstraints

section ConcreteNonRealizability

private def s9Level {m : ℕ} (F R : List (Fin m)) (x : Fin m) : ℕ :=
  if x ∈ F then 0 else if x ∈ R then 2 else 1

private def s9PerimSign {m : ℕ} (F R : List (Fin m)) (i j : Fin m) : ℤ :=
  let a := s9Level F R i
  let b := s9Level F R j
  if a < b ∨ (a = b ∧ a ≠ 1) then 1 else if b < a then -1 else 0

/-- Sparse 13-pattern integer mixture `S9` on `9` labels (`total = 92`, min canonical bias
`33 / 92`, at most one second continuation per `(a, c, d)` and at most one penultimate continuation
per `(a, b, d)`). -/
def S9Mixture : List (Fin 9 × Fin 9 × Fin 9 × Fin 9 × ℤ) :=
  [(0,1,4,5,6),(0,1,5,6,13),(0,1,6,7,5),(0,1,6,8,11),(0,2,7,8,11),
   (1,2,6,7,4),(1,2,7,8,5),(1,6,4,5,4),(2,3,7,8,13),(3,4,2,7,4),
   (3,4,7,8,6),(4,5,2,3,5),(5,6,3,4,5)]

/-- Structural verification of the sparse `S9` abstract obstruction: total weight 92, all tuples
sorted and disjoint with positive weight, every canonical bias ≥ `33 / 92`, still `> 1 / 3` after
5% uniform mixing, and unique `(a, c, d)` / `(a, b, d)` continuations. -/
theorem S9_obstruction :
    (S9Mixture.map fun t => t.2.2.2.2).sum = 92 ∧
    (S9Mixture.all fun (p, q, r, s, z) =>
      decide (p < q ∧ r < s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < z)) = true ∧
    (∀ i j : Fin 9, i < j →
      33 ≤ (S9Mixture.map fun (p, q, r, s, z) =>
        z * s9PerimSign [p, q] [r, s] i j).sum) ∧
    (∃ i j : Fin 9, i < j ∧
      (S9Mixture.map fun (p, q, r, s, z) =>
        z * s9PerimSign [p, q] [r, s] i j).sum = 33) ∧
    (1 : ℚ) / 3 < (19 / 20 : ℚ) * (33 / 92) ∧
    (S9Mixture.map fun t => (t.1, t.2.2.1, t.2.2.2.1)).Nodup ∧
    (S9Mixture.map fun t => (t.1, t.2.1, t.2.2.2.1)).Nodup := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, by decide, by decide⟩

/-- The `β`-uniformly mixed endpoint-tuple distribution of a 9-label abstract mixture `rows` of
total integer weight `tot`. -/
noncomputable def mixedEndLaw (rows : List (Fin 9 × Fin 9 × Fin 9 × Fin 9 × ℤ)) (tot : ℝ) (β : ℝ)
    (a b c d : Fin 9) : ℝ :=
  β / 3024 + (1 - β) *
    ((rows.filter fun t => t.1 == a && t.2.1 == b && t.2.2.1 == c && t.2.2.2.1 == d).map
      fun t => (t.2.2.2.2 : ℝ)).sum / tot

private lemma mixedEndLaw_M9_0178 (β : ℝ) :
    mixedEndLaw relaxedNineMixture 116 β 0 1 7 8 = β / 3024 + (1 - β) * 6 / 116 := by
  unfold mixedEndLaw relaxedNineMixture; norm_num

private lemma mixedEndLaw_M9_0278 (β : ℝ) :
    mixedEndLaw relaxedNineMixture 116 β 0 2 7 8 = β / 3024 + (1 - β) * 13 / 116 := by
  unfold mixedEndLaw relaxedNineMixture; norm_num

private lemma mixedEndLaw_M9_0378 (β : ℝ) :
    mixedEndLaw relaxedNineMixture 116 β 0 3 7 8 = β / 3024 := by
  unfold mixedEndLaw relaxedNineMixture; norm_num

private lemma mixedEndLaw_S9_1267 :
    mixedEndLaw S9Mixture 92 (1 / 20) 1 2 6 7 = 1 / (20 * 3024) + (19 : ℝ) * 4 / (20 * 92) := by
  unfold mixedEndLaw S9Mixture; norm_num

private lemma mixedEndLaw_S9_1067 :
    mixedEndLaw S9Mixture 92 (1 / 20) 1 0 6 7 = 1 / (20 * 3024) := by
  unfold mixedEndLaw S9Mixture; norm_num

private lemma mixedEndLaw_S9_2167 :
    mixedEndLaw S9Mixture 92 (1 / 20) 2 1 6 7 = 1 / (20 * 3024) := by
  unfold mixedEndLaw S9Mixture; norm_num

private lemma mixedEndLaw_S9_3467 :
    mixedEndLaw S9Mixture 92 (1 / 20) 3 4 6 7 = 1 / (20 * 3024) := by
  unfold mixedEndLaw S9Mixture; norm_num

private lemma mixedEndLaw_S9_4567 :
    mixedEndLaw S9Mixture 92 (1 / 20) 4 5 6 7 = 1 / (20 * 3024) := by
  unfold mixedEndLaw S9Mixture; norm_num

private lemma mixedEndLaw_S9_5367 :
    mixedEndLaw S9Mixture 92 (1 / 20) 5 3 6 7 = 1 / (20 * 3024) := by
  unfold mixedEndLaw S9Mixture; norm_num

/-- **Non-Realizability of the `M9` Abstract Witness**: no actual cap-`(2, 2)` designated
antichain `T` of size `9` in any finite poset can realize the `β`-mixed `M9` endpoint distribution
for any `0 ≤ β ≤ 995 / 1000` (in particular for `β = 1 / 20`). -/
theorem M9_not_realizable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {T : Finset α} (hT : IsDesignatedAntichain T) (hcaps : HasSideCaps T 2 2)
    (hcard : T.card = 9) {β : ℝ} (hβ1 : β ≤ 995 / 1000)
    (σ : Fin 9 ≃ T) :
    ¬ (∀ a b c d : Fin 9, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        endProb T (σ a).1 (σ b).1 (σ c).1 (σ d).1 =
          mixedEndLaw relaxedNineMixture 116 β a b c d) := by
  intro hlaw
  have hne : ∀ a b : Fin 9, a ≠ b → (σ a).1 ≠ (σ b).1 :=
    fun a b hab h => hab (σ.injective (Subtype.ext h))
  have hcomp := second_slot_competition hT hcaps (by omega)
    (σ 7).2 (σ 8).2 (hne 7 8 (by decide))
    (σ 0).2 (σ 1).2 (σ 2).2 (σ 3).2
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide)) (hne 0 3 (by decide))
    (hne 0 7 (by decide)) (hne 0 8 (by decide)) (hne 1 7 (by decide)) (hne 1 8 (by decide))
    (hne 2 7 (by decide)) (hne 2 8 (by decide)) (hne 3 7 (by decide)) (hne 3 8 (by decide))
  rw [hlaw 0 1 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hlaw 0 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hlaw 0 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mixedEndLaw_M9_0178, mixedEndLaw_M9_0278, mixedEndLaw_M9_0378] at hcomp
  nlinarith

/-- **Non-Realizability of the Sparse `S9` Abstract Witness**: no actual cap-`(2, 2)` designated
antichain `T` of size `9` in any finite poset can realize the `5%`-mixed `S9` endpoint
distribution. -/
theorem S9_not_realizable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {T : Finset α} (hT : IsDesignatedAntichain T) (hcaps : HasSideCaps T 2 2)
    (hcard : T.card = 9) (σ : Fin 9 ≃ T) :
    ¬ (∀ a b c d : Fin 9, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        endProb T (σ a).1 (σ b).1 (σ c).1 (σ d).1 =
          mixedEndLaw S9Mixture 92 (1 / 20) a b c d) := by
  intro hlaw
  have hne : ∀ a b : Fin 9, a ≠ b → (σ a).1 ≠ (σ b).1 :=
    fun a b hab h => hab (σ.injective (Subtype.ext h))
  let C := synthC T hT hcaps (by omega) (σ 6).1 (σ 7).1 (σ 6).2 (σ 7).2 (hne 6 7 (by decide))
  let B1 := synthB T hT hcaps (by omega) (σ 6).1 (σ 7).1 (σ 6).2 (σ 7).2
    (hne 6 7 (by decide)) (σ 1).1
  let b : ℝ := 1 / (20 * 3024)
  have hbud := heavy_first_budget_le_two hT hcaps (by omega)
    (σ 6).2 (σ 7).2 (hne 6 7 (by decide))
    (σ 3).2 (σ 4).2 (σ 5).2 (σ 4).2 (σ 5).2 (σ 3).2
    (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 4 5 (by decide))
    (hne 3 4 (by decide)) (hne 4 5 (by decide)) (hne 5 3 (by decide))
    (hne 3 6 (by decide)) (hne 3 7 (by decide)) (hne 4 6 (by decide)) (hne 4 7 (by decide))
    (hne 5 6 (by decide)) (hne 5 7 (by decide))
    (hne 4 6 (by decide)) (hne 4 7 (by decide)) (hne 5 6 (by decide)) (hne 5 7 (by decide))
    (hne 3 6 (by decide)) (hne 3 7 (by decide))
  rw [hlaw 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hlaw 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hlaw 5 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mixedEndLaw_S9_3467, mixedEndLaw_S9_4567, mixedEndLaw_S9_5367] at hbud
  have hC_ge : b / 18 ≤ C := by
    by_contra hlt; push Not at hlt
    exact hbud ⟨by linarith, by linarith, by linarith⟩
  have hB1_le : B1 ≤ b := by
    have h1 := synthB_le_endProb hT hcaps (by omega)
      (σ 6).2 (σ 7).2 (hne 6 7 (by decide))
      (σ 1).2 (σ 0).2 (hne 1 0 (by decide)) (hne 1 6 (by decide)) (hne 1 7 (by decide))
      (hne 0 6 (by decide)) (hne 0 7 (by decide))
    rw [hlaw 1 0 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        mixedEndLaw_S9_1067] at h1
    exact h1
  have hC_le : C ≤ B1 := synthC_le_synthB hT hcaps (by omega)
    (σ 6).2 (σ 7).2 (hne 6 7 (by decide)) (σ 1).1
  have hrev := reverse_moment_bound hT hcaps (by omega)
    (σ 6).2 (σ 7).2 (hne 6 7 (by decide))
    (σ 1).2 (σ 2).2 (hne 1 2 (by decide)) (hne 1 6 (by decide)) (hne 1 7 (by decide))
    (hne 2 6 (by decide)) (hne 2 7 (by decide))
  rw [hlaw 1 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hlaw 2 1 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mixedEndLaw_S9_1267, mixedEndLaw_S9_2167] at hrev
  have hC_nn : 0 ≤ C := synthC_nonneg hT hcaps (by omega) (σ 6).2 (σ 7).2 (hne 6 7 (by decide))
  have hsum_le : C + B1 ≤ 2 * b := by linarith
  have hsum_nn : 0 ≤ C + B1 := by linarith
  have hsq_le : (C + B1) ^ 2 ≤ (2 * b) ^ 2 := by nlinarith
  have hW_sq : (b + (19 : ℝ) * 4 / (20 * 92)) ^ 2 * (b / 18) ≤
      (b + (19 : ℝ) * 4 / (20 * 92)) ^ 2 * C :=
    mul_le_mul_of_nonneg_left hC_ge (sq_nonneg _)
  have hbound : (b + (19 : ℝ) * 4 / (20 * 92)) ^ 2 * (b / 18) ≤ 4 * (2 * b) ^ 2 * b := by
    have hrhs : 4 * (C + B1) ^ 2 * b ≤ 4 * (2 * b) ^ 2 * b := by
      have hb_pos : 0 < b := by dsimp only [b]; norm_num
      nlinarith
    exact hW_sq.trans (hrev.trans hrhs)
  dsimp only [b] at hbound
  norm_num at hbound

end ConcreteNonRealizability

end DesignatedAntichainBalance
