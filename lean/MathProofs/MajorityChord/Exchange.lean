import MathProofs.MajorityChord.Basic

/-!
# Exchange at two positions

A backward extension fails to swap exactly when an incoming or outgoing
edge crosses a moving endpoint. Only failures with the third point outside
the two positions cost a vote in the sharpened inequality.
-/

namespace MajorityChord

open Finset

variable {α : Type*} [DecidableEq α] {r : α → α → Prop} {x y z : α} {L : List α}

def exchange (x y : α) (L : List α) := L.map (Equiv.swap x y)

theorem exchange_twice (x y : α) (L : List α) :
    exchange x y (exchange x y L) = L := by
  simp [exchange, List.map_map, Function.comp_def]

theorem exchange_idx (x y z : α) (L : List α) :
    (exchange x y L).idxOf z = L.idxOf (Equiv.swap x y z) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have e : Equiv.swap x y a = z ↔ a = Equiv.swap x y z := by
      rw [← (Equiv.swap x y).injective.eq_iff (a := a) (b := Equiv.swap x y z), Equiv.swap_apply_self]
    simp only [exchange, List.map_cons, List.idxOf_cons, beq_iff_eq, e] at *
    rw [ih]

theorem Listing.exchange (h : Listing L) (x y : α) : Listing (MajorityChord.exchange x y L) := by
  refine ⟨h.nodup.map (Equiv.swap x y).injective, fun v => ?_⟩
  exact List.mem_map.mpr ⟨_, h.full (Equiv.swap x y v), Equiv.swap_apply_self ..⟩

/-- The two possible witnesses of a failed backward swap. -/
def Blocked (r : α → α → Prop) (x y : α) (L : List α) : Prop :=
  (∃ d, r d x ∧ L.idxOf y < L.idxOf d) ∨ (∃ u, r y u ∧ L.idxOf u < L.idxOf x)

def Between (L : List α) (y z x : α) : Prop :=
  L.idxOf y < L.idxOf z ∧ L.idxOf z < L.idxOf x

theorem Blocked.backward (h : Blocked r x y L) (hl : Respects r L) :
    L.idxOf y < L.idxOf x := by
  rcases h with ⟨d,hd,hlt⟩ | ⟨u,hu,hlt⟩
  · exact hlt.trans (hl d x hd)
  · exact (hl y u hu).trans hlt

theorem Blocked.witness [IsTrans α r] (h : Blocked r x y L) (hl : Respects r L)
    (hi : Inc r x y) :
    (∃ d, r d x ∧ Inc r d y ∧ Between L y d x) ∨
    (∃ u, r y u ∧ Inc r x u ∧ Between L y u x) := by
  rcases h with ⟨d,hd,hlt⟩ | ⟨u,hu,hlt⟩
  · exact .inl ⟨d,hd,⟨fun e => hlt.ne (congrArg L.idxOf e.symm),
      fun he => hlt.not_gt (hl d y he),fun he => hi.2.2 (trans_of r he hd)⟩,hlt,hl d x hd⟩
  · exact .inr ⟨u,hu,⟨fun e => hlt.ne (congrArg L.idxOf e.symm),
      fun he => hlt.not_gt (hl x u he),fun he => hi.2.2 (trans_of r hu he)⟩,hl y u hu,hlt⟩

theorem Critical.unblocked (h : Critical r x y) (hl : Respects r L) : ¬Blocked r x y L := by
  rintro (⟨d,hd,hlt⟩ | ⟨u,hu,hlt⟩)
  · exact (hl d y (h.1 d hd)).not_gt hlt
  · exact (hl x u (h.2 u hu)).not_gt hlt

theorem exchange_iff (hi : Inc r x y) (h : Listing L) (hl : Respects r L)
    (hb : L.idxOf y < L.idxOf x) :
    Respects r (exchange x y L) ↔ ¬Blocked r x y L := by
  constructor
  · intro hs
    rintro (⟨d,hd,hlt⟩ | ⟨u,hu,hlt⟩)
    · have dx : d ≠ x := by rintro rfl; exact (lt_irrefl _) (hl d d hd)
      have dy : d ≠ y := by rintro rfl; exact hi.2.2 hd
      have e := hs d x hd
      rw [exchange_idx, exchange_idx, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne dx dy] at e
      omega
    · have ux : u ≠ x := by rintro rfl; exact hi.2.2 hu
      have uy : u ≠ y := by rintro rfl; exact (lt_irrefl _) (hl u u hu)
      have e := hs y u hu
      rw [exchange_idx, exchange_idx, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne ux uy] at e
      omega
  · intro hB a b hab
    have e := hl a b hab
    rw [exchange_idx, exchange_idx]
    by_cases ax : a = x
    · subst a
      have bx : b ≠ x := by rintro rfl; omega
      have by' : b ≠ y := by rintro rfl; omega
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne bx by']
      omega
    by_cases by' : b = y
    · subst b
      have ay : a ≠ y := by rintro rfl; omega
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ax ay]
      omega
    by_cases ay : a = y
    · subst a
      have bx : b ≠ x := fun he => hi.2.2 (he ▸ hab)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne bx by']
      have hn := h.ne bx
      exact lt_of_not_ge fun he => hB (.inr ⟨b,hab,lt_of_le_of_ne he hn⟩)
    rw [Equiv.swap_apply_of_ne_of_ne ax ay]
    by_cases bx : b = x
    · subst b
      rw [Equiv.swap_apply_left]
      exact lt_of_not_ge fun he => hB (.inl ⟨a,hab,lt_of_le_of_ne he (h.ne (Ne.symm ay))⟩)
    rw [Equiv.swap_apply_of_ne_of_ne bx by']
    exact e

variable [Fintype α]

open Classical in
noncomputable def defect (r : α → α → Prop) (x y : α) : ℕ :=
  #{L ∈ extensions r | Blocked r x y L}

open Classical in
noncomputable def loss (r : α → α → Prop) (x y z : α) : ℕ :=
  #{L ∈ extensions r | Blocked r x y L ∧ ¬Between L y z x}

theorem loss_le (r : α → α → Prop) (x y z : α) : loss r x y z ≤ defect r x y := by
  classical
  apply card_le_card
  intro L hL
  obtain ⟨hm,hb,_⟩ := mem_filter.mp hL
  exact mem_filter.mpr ⟨hm,hb⟩

theorem Critical.defect_zero (h : Critical r x y) : defect r x y = 0 := by
  classical
  exact card_eq_zero.mpr (filter_eq_empty_iff.mpr
    fun _ hL => h.unblocked ((mem_extensions r).mp hL).2)

/-- Sum a function over the extensions after swapping wherever allowed. -/
theorem sum_exchange (r : α → α → Prop) (x y : α) (f : List α → ℕ) :
    (∑ L ∈ extensions r, if exchange x y L ∈ extensions r then f (exchange x y L) else f L) =
      ∑ L ∈ extensions r, f L := by
  let s := extensions r
  let t := fun L => if exchange x y L ∈ s then exchange x y L else L
  have mem : ∀ L ∈ s, t L ∈ s := by intro L h; unfold t; split <;> assumption
  have inv : ∀ L ∈ s, t (t L) = L := by
    intro L h
    by_cases he : exchange x y L ∈ s <;> simp [t, he, exchange_twice, h]
  apply sum_bij' (fun L _ => t L) (fun L _ => t L) mem mem inv inv
  intro L _
  unfold t s
  split <;> rfl

/-- Sharpened chord inequality, in counts with common denominator the number
of linear extensions. The defect excludes the middle position event. -/
theorem exchange_bound (hi : Inc r x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    2 * votes r y x ≤ votes r z x + votes r y z + loss r x y z := by
  classical
  let s := extensions r
  let a := fun L : List α => if L.idxOf y < L.idxOf x then 1 else 0
  let b := fun L : List α => (if L.idxOf z < L.idxOf x then 1 else 0) +
    (if L.idxOf y < L.idxOf z then 1 else 0) +
    (if Blocked r x y L ∧ ¬Between L y z x then 1 else 0)
  have point : ∀ L ∈ s, 2 * (a L + (if exchange x y L ∈ s then a (exchange x y L) else a L)) ≤
      b L + (if exchange x y L ∈ s then b (exchange x y L) else b L) := by
    intro L hL
    obtain ⟨h,hl⟩ := (mem_extensions r).mp hL
    have hne := h.ne hi.1
    have h1 := h.ne hzx
    have h2 := h.ne hzy
    by_cases he : exchange x y L ∈ s
    · rw [ite_eq_left he, ite_eq_left he]
      simp only [a,b, exchange_idx, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hzx hzy]
      split_ifs <;> omega
    · rw [ite_eq_right he, ite_eq_right he]
      by_cases hb : L.idxOf y < L.idxOf x
      · have ho : Blocked r x y L := by
          by_contra hn
          exact he ((mem_extensions r).mpr ⟨h.exchange x y,(exchange_iff hi h hl hb).mpr hn⟩)
        simp only [a,b, ite_eq_left hb, ho, true_and, Between]
        split_ifs <;> omega
      · simp [a,hb]
  have total := sum_le_sum point
  unfold s at total
  rw [← mul_sum, sum_add_distrib, sum_exchange, sum_add_distrib, sum_exchange] at total
  have ha : ∑ L ∈ extensions r, a L = votes r y x := by simp [a, votes, sum_boole]
  have hb : ∑ L ∈ extensions r, b L = votes r z x + votes r y z + loss r x y z := by
    simp [b, votes, loss, sum_add_distrib, sum_boole]
  rw [ha,hb] at total
  omega

theorem chord_bound (hi : Inc r x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    2 * votes r y x ≤ votes r z x + votes r y z + defect r x y :=
  (exchange_bound hi hzx hzy).trans (Nat.add_le_add_left (loss_le r x y z) _)

theorem critical_shorter (hi : Inc r x y) (hc : Critical r x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    votes r y x ≤ votes r z x ∨ votes r y x ≤ votes r y z := by
  have := chord_bound hi hzx hzy
  rw [hc.defect_zero] at this
  omega

end MajorityChord
