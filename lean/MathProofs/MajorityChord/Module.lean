import MathProofs.MajorityChord.Localization

/-!
# Transferring a threshold across a chain

For an autonomous copy of the order with just one edge on three vertices,
two swaps prove both the internal counts and the required external bound.
-/

namespace MajorityChord
open Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {r : α → α → Prop}
variable {M L : List α} {a b c z : α}

/-- At the two ends of the chain, one of the adjacent pairs must qualify.
The extra unit in the gap bound allows rounding a real target up to whole votes. -/
theorem adjacent_transfer (h : Majority r M) (hab : M.idxOf a < M.idxOf b)
    {t : ℕ} (ht : t ≤ votes r b a)
    (chain : ∀ x y, Between M a x b → Between M a y b → M.idxOf x < M.idxOf y → r x y)
    (gap : ∀ z, Between M a z b → votes r z b + 2 * t ≤ votes r z a + (extensions r).card + 1) :
    ∃ x y, Adjacent M x y ∧ t ≤ minority r x y := by
  by_cases e : Adjacent M a b
  · exact ⟨a,b,e,by rwa [h.minority_eq hab]⟩
  unfold Adjacent at e
  have hl := List.idxOf_lt_length_iff.mpr (h.full b)
  obtain ⟨x,hx⟩ := h.toListing.atIndex (i := M.idxOf a + 1) (by omega)
  obtain ⟨y,hy⟩ := h.toListing.atIndex (i := M.idxOf b - 1) (by omega)
  have mx : Between M a x b := ⟨by omega, by omega⟩
  have my : Between M a y b := ⟨by omega, by omega⟩
  by_cases good : t ≤ votes r x a
  · exact ⟨a,x,hx,by rwa [h.minority_eq mx.1]⟩
  have mono : votes r y a ≤ votes r x a := by
    by_cases eq : x = y
    · rw [eq]
    have hne := h.toListing.ne eq
    have hr := chain x y mx my (by omega)
    apply card_le_card
    intro K hK
    obtain ⟨hm,hb⟩ := mem_filter.mp hK
    exact mem_filter.mpr ⟨hm,(((mem_extensions r).mp hm).2 x y hr).trans hb⟩
  refine ⟨y,b,by unfold Adjacent; omega,?_⟩
  rw [h.minority_eq my.2]
  have := gap y my
  have := votes_add r (show y ≠ b from fun he => my.2.ne (congrArg M.idxOf he))
  omega

/-- The three labels induce just a < c and have identical external relations. -/
structure AutonomousThree (r : α → α → Prop) (a b c : α) : Prop where
  ab : Inc r a b
  bc : Inc r b c
  ac : a ≠ c
  edge : r a c
  outside : ∀ z, z ≠ a → z ≠ b → z ≠ c →
    (r z a ↔ r z b) ∧ (r z b ↔ r z c) ∧ (r a z ↔ r b z) ∧ (r b z ↔ r c z)

namespace AutonomousThree

omit [Fintype α] in
theorem reorder (d : AutonomousThree r a b c) (hl : Respects r L)
    (x y : α) (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c)
    (he : L.idxOf (Equiv.swap x y a) < L.idxOf (Equiv.swap x y c)) :
    Respects r (exchange x y L) := by
  have fixed : ∀ w, w ≠ a → w ≠ b → w ≠ c → Equiv.swap x y w = w := by
    intro w wa wb wc
    exact Equiv.swap_apply_of_ne_of_ne (by rcases hx with rfl|rfl|rfl <;> assumption)
      (by rcases hy with rfl|rfl|rfl <;> assumption)
  have inside : ∀ w, w = a ∨ w = b ∨ w = c →
      Equiv.swap x y w = a ∨ Equiv.swap x y w = b ∨ Equiv.swap x y w = c := by
    intro w hw
    by_cases wx : w = x
    · rwa [wx, Equiv.swap_apply_left]
    by_cases wy : w = y
    · rwa [wy, Equiv.swap_apply_right]
    rwa [Equiv.swap_apply_of_ne_of_ne wx wy]
  intro u v huv
  rw [exchange_idx, exchange_idx]
  have h := hl u v huv
  by_cases hu : u = a ∨ u = b ∨ u = c
  · by_cases hv : v = a ∨ v = b ∨ v = c
    · have hac := hl a c d.edge
      rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
        first | exact he | exact (d.ab.2.1 huv).elim | exact (d.ab.2.2 huv).elim |
          exact (d.bc.2.1 huv).elim | exact (d.bc.2.2 huv).elim | omega
    · push Not at hv
      rw [fixed v hv.1 hv.2.1 hv.2.2]
      obtain ⟨_,_,p,q⟩ := d.outside v hv.1 hv.2.1 hv.2.2
      apply hl
      have orig : r c v := by
        rcases hu with rfl|rfl|rfl <;> simpa only [p,q] using huv
      rcases inside u hu with e|e|e <;> simp only [e,p,q] <;> exact orig
  · push Not at hu
    rw [fixed u hu.1 hu.2.1 hu.2.2]
    by_cases hv : v = a ∨ v = b ∨ v = c
    · obtain ⟨p,q,_,_⟩ := d.outside u hu.1 hu.2.1 hu.2.2
      apply hl
      have orig : r u c := by
        rcases hv with rfl|rfl|rfl <;> simpa only [p,q] using huv
      rcases inside v hv with e|e|e <;> simp only [e,p,q] <;> exact orig
    · push Not at hv
      rwa [fixed v hv.1 hv.2.1 hv.2.2]

theorem swap_ab (d : AutonomousThree r a b c) (hm : L ∈ extensions r)
    (hbc : L.idxOf b < L.idxOf c) : exchange a b L ∈ extensions r := by
  obtain ⟨listing,hl⟩ := (mem_extensions r).mp hm
  refine (mem_extensions r).mpr ⟨listing.exchange a b,
    d.reorder hl a b (.inl rfl) (.inr (.inl rfl)) ?_⟩
  rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne d.ac.symm d.bc.1.symm]

theorem swap_bc (d : AutonomousThree r a b c) (hm : L ∈ extensions r)
    (hab : L.idxOf a < L.idxOf b) : exchange b c L ∈ extensions r := by
  obtain ⟨listing,hl⟩ := (mem_extensions r).mp hm
  refine (mem_extensions r).mpr ⟨listing.exchange b c,
    d.reorder hl b c (.inr (.inl rfl)) (.inr (.inr rfl)) ?_⟩
  rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d.ab.1 d.ac]

/-- The internal orders bac, abc and acb are equinumerous. -/
theorem thirds (d : AutonomousThree r a b c) :
    3 * votes r b a = (extensions r).card ∧ votes r b a = votes r c b := by
  let mid := {L ∈ extensions r | L.idxOf a < L.idxOf b ∧ L.idxOf b < L.idxOf c}
  have left : votes r b a = mid.card := by
    refine card_bij' (fun L _ => exchange a b L) (fun L _ => exchange a b L)
      ?_ ?_ (fun L _ => exchange_twice ..) (fun L _ => exchange_twice ..)
    · intro K h
      obtain ⟨hm,hba⟩ := mem_filter.mp h
      have hac := ((mem_extensions r).mp hm).2 a c d.edge
      refine mem_filter.mpr ⟨d.swap_ab hm (hba.trans hac),?_⟩
      simp only [exchange_idx, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne d.ac.symm d.bc.1.symm]
      exact ⟨hba,hac⟩
    · intro K h
      obtain ⟨hm,hab,hbc⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨d.swap_ab hm hbc,?_⟩
      rwa [exchange_idx, exchange_idx, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have right : votes r c b = mid.card := by
    refine card_bij' (fun L _ => exchange b c L) (fun L _ => exchange b c L)
      ?_ ?_ (fun L _ => exchange_twice ..) (fun L _ => exchange_twice ..)
    · intro K h
      obtain ⟨hm,hcb⟩ := mem_filter.mp h
      have hac := ((mem_extensions r).mp hm).2 a c d.edge
      refine mem_filter.mpr ⟨d.swap_bc hm (hac.trans hcb),?_⟩
      simp only [exchange_idx, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne d.ab.1 d.ac]
      exact ⟨hac,hcb⟩
    · intro K h
      obtain ⟨hm,hab,hbc⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨d.swap_bc hm hab,?_⟩
      rwa [exchange_idx, exchange_idx, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have part : mid.card + votes r c b = votes r a b := by
    let s := {L ∈ extensions r | L.idxOf a < L.idxOf b}
    have part := card_filter_add_card_filter_not (s := s) fun K => K.idxOf b < K.idxOf c
    have rest : {K ∈ s | ¬K.idxOf b < K.idxOf c} =
        {K ∈ extensions r | K.idxOf c < K.idxOf b} := by
      ext K
      simp only [s,mem_filter,and_assoc]
      apply and_congr_right
      intro hm
      obtain ⟨listing,hl⟩ := (mem_extensions r).mp hm
      have := listing.ne d.bc.1
      have := hl a c d.edge
      omega
    rw [rest] at part
    unfold s at part
    rw [filter_filter] at part
    exact part
  have := votes_add r d.ab.1
  omega

/-- Swap a and b on the part where b precedes c. The complement
contributes at most one third of the sample. -/
theorem gap (d : AutonomousThree r a b c) (za : z ≠ a) (zb : z ≠ b) :
    votes r z b ≤ votes r z a + votes r c b := by
  unfold votes
  rw [← card_filter_add_card_filter_not (fun K : List α => K.idxOf b < K.idxOf c)
    (s := {K ∈ extensions r | K.idxOf z < K.idxOf b})]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (exchange a b)
    · intro K hK
      obtain ⟨hk,hbc⟩ := mem_filter.mp hK
      obtain ⟨hm,hzb⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨d.swap_ab hm hbc,?_⟩
      rwa [exchange_idx, exchange_idx, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne za zb]
    · exact (Function.LeftInverse.injective (g := exchange a b)
        (exchange_twice a b)).injOn
  · apply card_le_card
    intro K hK
    obtain ⟨hk,hbc⟩ := mem_filter.mp hK
    have hm := (mem_filter.mp hk).1
    have := ((mem_extensions r).mp hm).1.ne d.bc.1
    exact mem_filter.mpr ⟨hm,by omega⟩

theorem adjacent_third (d : AutonomousThree r a b c) (h : Majority r M) (hw : WidthLE3 r) :
    ∃ x y, Adjacent M x y ∧ (extensions r).card ≤ 3 * minority r x y := by
  obtain ⟨hn,he⟩ := d.thirds
  have forward : ∀ u v, u ≠ v → votes r v u = votes r b a → M.idxOf u < M.idxOf v := by
    intro u v huv eq
    rcases lt_or_gt_of_ne (h.toListing.ne huv) with lt | gt
    · exact lt
    have := h.wins v u gt
    have := votes_add r huv
    omega
  have hab := forward a b d.ab.1 rfl
  have hbc := forward b c d.bc.1 he.symm
  have inc : ∀ w, Between M a w b → Inc r a w ∧ Inc r b w := by
    rintro w ⟨haw,hwb⟩
    have aw : a ≠ w := fun e => haw.ne (congrArg M.idxOf e)
    have wb : w ≠ b := fun e => hwb.ne (congrArg M.idxOf e)
    obtain ⟨p,_,q,_⟩ := d.outside w aw.symm wb
      (fun e => (hwb.trans hbc).ne (congrArg M.idxOf e))
    exact ⟨⟨aw,fun e => h.no_reverse hwb (q.mp e),h.no_reverse haw⟩,
      ⟨wb.symm,h.no_reverse hwb,fun e => h.no_reverse haw (p.mpr e)⟩⟩
  have chain : ∀ x y, Between M a x b → Between M a y b → M.idxOf x < M.idxOf y → r x y := by
    intro x y hx hy hxy
    by_contra hne
    exact hw a b x y d.ab (inc x hx).1 (inc y hy).1 (inc x hx).2 (inc y hy).2
      ⟨fun e => hxy.ne (congrArg M.idxOf e),hne,h.no_reverse hxy⟩
  have cap : ∀ w, Between M a w b →
      votes r w b + 2 * votes r b a ≤ votes r w a + (extensions r).card + 1 := by
    intro w hw'
    have := d.gap (inc w hw').1.1.symm (inc w hw').2.1.symm
    omega
  obtain ⟨x,y,hxy,ht⟩ := adjacent_transfer h hab le_rfl chain cap
  exact ⟨x,y,hxy,by omega⟩

end AutonomousThree
end MajorityChord
