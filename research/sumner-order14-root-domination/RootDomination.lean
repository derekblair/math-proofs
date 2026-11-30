import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

open scoped BigOperators

namespace SumnerRoot

variable {α : Type*} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]

def IsTournament : Prop :=
  (∀ a, ¬ r a a) ∧
    (∀ a b, a ≠ b → (r a b ∨ r b a) ∧ ¬ (r a b ∧ r b a))

def CommonOut (s : Finset α) (t : ℕ) : Prop :=
  ∀ u : Finset α, u ⊆ s → u.card ≤ t →
    ∃ z ∈ s, z ∉ u ∧ ∀ a ∈ u, r a z

omit [DecidableEq α] in
private theorem card_filter_indicator (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then (1 : ℕ) else 0 := by
  simpa using (Finset.sum_filter (s := s) p (fun _ => (1 : ℕ)))

private theorem degree_split (hr : IsTournament r) (s : Finset α)
    (a : α) (ha : a ∈ s) :
    (s.filter (r a)).card + (s.filter (fun b => r b a)).card + 1 = s.card := by
  have hdis : Disjoint (s.filter (r a)) (s.filter (fun b => r b a)) := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb1 hb2
    have hab := (Finset.mem_filter.mp hb1).2
    have hba := (Finset.mem_filter.mp hb2).2
    by_cases e : a = b
    · subst b
      exact hr.1 a hab
    · exact (hr.2 a b e).2 ⟨hab, hba⟩
  have he :
      s.filter (r a) ∪ s.filter (fun b => r b a) = s.erase a := by
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hb, hab⟩ | ⟨hb, hba⟩)
      · refine ⟨?_, hb⟩
        intro e
        subst b
        exact hr.1 a hab
      · refine ⟨?_, hb⟩
        intro e
        subst b
        exact hr.1 a hba
    · rintro ⟨hne, hb⟩
      exact (hr.2 a b hne.symm).1.imp (fun h => ⟨hb,h⟩) (fun h => ⟨hb,h⟩)
  have hh := Finset.card_union_of_disjoint hdis
  rw [he, Finset.card_erase_of_mem ha] at hh
  have hp := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private theorem exists_low_out (hr : IsTournament r) (s : Finset α)
    (hs : s.Nonempty) :
    ∃ a ∈ s, 2 * (s.filter (r a)).card + 1 ≤ s.card := by
  have hsum :
      (∑ a ∈ s, (s.filter (r a)).card) =
        ∑ a ∈ s, (s.filter (fun b => r b a)).card := by
    simp only [card_filter_indicator]
    exact Finset.sum_comm
  by_contra h
  have hlt : ∀ a ∈ s, (s.filter (fun b => r b a)).card < (s.filter (r a)).card := by
    intro a ha
    have hu : ¬ (2 * (s.filter (r a)).card + 1 ≤ s.card) := fun hu => h ⟨a,ha,hu⟩
    have he := degree_split r hr s a ha
    omega
  exact (not_lt_of_ge hsum.le) (Finset.sum_lt_sum_of_nonempty hs hlt)

/-- Common-out-neighbor domination forces exponentially many vertices. -/
theorem card_commonOut (hr : IsTournament r) (t : ℕ) (s : Finset α)
    (h : CommonOut r s t) : 2 ^ (t + 1) ≤ s.card + 1 := by
  induction t generalizing s with
  | zero =>
      obtain ⟨x,hx,_,_⟩ := h ∅ (Finset.empty_subset _) (by simp)
      have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
      change (2 : ℕ) ≤ s.card + 1
      omega
  | succ t ih =>
      obtain ⟨x,hx,_,_⟩ := h ∅ (Finset.empty_subset _) (by simp)
      obtain ⟨a,ha,hle⟩ := exists_low_out r hr s ⟨x,hx⟩
      have hsmall : CommonOut r (s.filter (r a)) t := by
        intro u hu hcard
        have hass : insert a u ⊆ s := by
          intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact ha
          · exact (Finset.mem_filter.mp (hu hb)).1
        have hnot : a ∉ u := fun hau => hr.1 a (Finset.mem_filter.mp (hu hau)).2
        obtain ⟨z,hz,hnz,hall⟩ := h (insert a u) hass (by
          rw [Finset.card_insert_of_notMem hnot]
          omega)
        exact ⟨z,Finset.mem_filter.mpr ⟨hz,hall a (Finset.mem_insert_self _ _)⟩,
          (fun hzu => hnz (Finset.mem_insert_of_mem hzu)),
          (fun b hb => hall b (Finset.mem_insert_of_mem hb))⟩
      have bound := ih _ hsmall
      change 2 ^ ((t+1)+1) ≤ s.card + 1
      rw [Nat.pow_succ]
      omega

/-- Outdegree caps upper-bound the order of an induced subtournament. -/
theorem card_maxOut (hr : IsTournament r) (s : Finset α) (D : ℕ)
    (h : ∀ a ∈ s, (s.filter (r a)).card ≤ D) : s.card ≤ 2 * D + 1 := by
  by_cases hs : s.Nonempty
  · have hrev : IsTournament (fun a b => r b a) := by
      refine ⟨hr.1, ?_⟩
      intro a b hab
      obtain ⟨ht, hx⟩ := hr.2 a b hab
      exact ⟨ht.symm, fun c => hx ⟨c.2,c.1⟩⟩
    obtain ⟨a,ha,hlo⟩ := exists_low_out (fun a b => r b a) hrev s hs
    have hsplit := degree_split r hr s a ha
    have hcap := h a ha
    omega
  · have hzero : s.card = 0 := by
      apply Nat.eq_zero_of_not_pos
      exact fun p => hs (Finset.card_pos.mp p)
    omega

theorem commonOut_degree_cap (hr : IsTournament r) (s : Finset α) (D t : ℕ)
    (hd : ∀ a ∈ s, (s.filter (r a)).card ≤ D) (ht : CommonOut r s t) :
    2 ^ (t + 1) ≤ 2 * D + 2 := by
  have lo := card_commonOut r hr t s ht
  have hi := card_maxOut r hr s D hd
  omega

theorem no_S3_with_cap6 (hr : IsTournament r) (s : Finset α)
    (hd : ∀ a ∈ s, (s.filter (r a)).card ≤ 6) : ¬ CommonOut r s 3 := by
  intro ht
  have k := commonOut_degree_cap r hr s 6 3 hd ht
  change (16 : ℕ) ≤ 14 at k
  omega

theorem no_S4_on_26 (hr : IsTournament r) (s : Finset α) (hs : s.card ≤ 26) :
    ¬ CommonOut r s 4 := by
  intro ht
  have k := card_commonOut r hr 4 s ht
  change (32 : ℕ) ≤ s.card + 1 at k
  omega

#print axioms card_commonOut
#print axioms card_maxOut
#print axioms commonOut_degree_cap
#print axioms no_S3_with_cap6
#print axioms no_S4_on_26
end SumnerRoot
