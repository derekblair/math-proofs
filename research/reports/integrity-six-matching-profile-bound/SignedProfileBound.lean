import Mathlib

namespace SignedProfileBound
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] [PartialOrder α]

/-- Strict predecessor/successor sets of one outsider over a finite
induced anchor order. -/
def Valid (s : Finset α) (P : Finset α × Finset α) : Prop :=
  P.1 ⊆ s ∧ P.2 ⊆ s ∧
  (∀ x∈P.1, ∀ y∈s, y<x → y∈P.1) ∧
  (∀ x∈P.2, ∀ y∈s, x<y → y∈P.2) ∧
  (∀ x∈P.1, ∀ y∈P.2, x<y)

abbrev Profile (s : Finset α) := {P : Finset α × Finset α // Valid s P}

def shrink (s : Finset α) (a : α) (p : Profile s) : Profile (s.erase a) := by
  refine ⟨(p.1.1.erase a,p.1.2.erase a),?_⟩
  rcases p.2 with ⟨down,up,hd,hu,hsep⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨hne,down hx⟩
  · intro x hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨hne,up hx⟩
  · intro x hx y hy h
    obtain ⟨hne,hys⟩ := Finset.mem_erase.mp hy
    exact Finset.mem_erase.mpr ⟨hne,hd _ (Finset.mem_erase.mp hx).2 _ hys h⟩
  · intro x hx y hy h
    obtain ⟨hne,hys⟩ := Finset.mem_erase.mp hy
    exact Finset.mem_erase.mpr ⟨hne,hu _ (Finset.mem_erase.mp hx).2 _ hys h⟩
  · intro x hx y hy
    exact hsep _ (Finset.mem_erase.mp hx).2 _ (Finset.mem_erase.mp hy).2

lemma equal_of_erase_and_mem {a : α} {s t : Finset α}
    (he : s.erase a=t.erase a) (hm : a∈s ↔ a∈t) : s=t := by
  ext b
  by_cases h : b=a
  · simpa [h] using hm
  · have hh : b∈s.erase a ↔ b∈t.erase a := by rw [he]
    simpa [h] using hh

lemma disjoint {s : Finset α} (p : Profile s) {a : α} (hd : a∈p.1.1) :
    a∉p.1.2 := fun hu => (lt_irrefl a) (p.2.2.2.2.2 _ hd _ hu)

lemma top_empty {s : Finset α} {a : α} (p : Profile s)
    (maximal : ∀ y∈s, ¬ a<y) (ha : a∈p.1.1) :
    p.1.2=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact maximal y (p.2.2.1 hy) (p.2.2.2.2.2 _ ha _ hy)

noncomputable def special (s : Finset α) (a : α) : Finset α × Finset α := by
  classical
  exact (s.filter (fun y => y<a), ∅)

lemma both_directions {s : Finset α} {a : α}
    (maximal : ∀ y∈s, ¬ a<y) {p q : Profile s}
    (hp : a∈p.1.1) (hq : a∈q.1.2)
    (h : shrink s a p=shrink s a q) :
    (shrink s a p).1=special s a := by
  classical
  have hD : p.1.1.erase a=q.1.1.erase a := congrArg (fun (x : Profile (s.erase a)) => x.1.1) h
  apply Prod.ext
  · apply Finset.ext
    intro b
    change b∈p.1.1.erase a ↔ b∈s.filter (fun y => y<a)
    constructor
    · intro hb
      have hqD : b∈q.1.1.erase a := hD ▸ hb
      exact Finset.mem_filter.mpr ⟨p.2.1 (Finset.mem_erase.mp hb).2,
        q.2.2.2.2.2 _ (Finset.mem_erase.mp hqD).2 _ hq⟩
    · intro hb
      obtain ⟨hs,hlt⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_erase.mpr ⟨ne_of_lt hlt,p.2.2.2.1 _ hp _ hs hlt⟩
  · exact (by change p.1.2.erase a=∅; rw [top_empty p maximal hp]; simp)

noncomputable def encode (s : Finset α) (a : α) (p : Profile s) :
    (Profile (s.erase a) × Bool) ⊕ Unit := by
  classical
  exact if a∈p.1.1 ∧ (shrink s a p).1=special s a then Sum.inr ()
    else Sum.inl (shrink s a p,decide (a∈p.1.1 ∨ a∈p.1.2))

theorem encode_injective (s : Finset α) (a : α)
    (maximal : ∀ y∈s, ¬ a<y) : Function.Injective (encode s a) := by
  classical
  intro p q he
  let cp := a∈p.1.1 ∧ (shrink s a p).1=special s a
  let cq := a∈q.1.1 ∧ (shrink s a q).1=special s a
  change (if cp then Sum.inr () else Sum.inl (shrink s a p,decide (a∈p.1.1 ∨ a∈p.1.2))) =
         (if cq then Sum.inr () else Sum.inl (shrink s a q,decide (a∈q.1.1 ∨ a∈q.1.2))) at he
  have reassemble (hs : (shrink s a p).1=(shrink s a q).1)
      (hd : a∈p.1.1 ↔ a∈q.1.1) (hu : a∈p.1.2 ↔ a∈q.1.2) : p=q := by
    apply Subtype.ext
    exact Prod.ext (equal_of_erase_and_mem (congrArg Prod.fst hs) hd)
      (equal_of_erase_and_mem (congrArg Prod.snd hs) hu)
  by_cases hp : cp
  · by_cases hq : cq
    · exact reassemble (hp.2.trans hq.2.symm) (iff_of_true hp.1 hq.1)
        (iff_of_false (disjoint p hp.1) (disjoint q hq.1))
    · simp only [hp,hq,ite_true,ite_false] at he
      contradiction
  · by_cases hq : cq
    · simp only [hp,hq,ite_true,ite_false] at he
      contradiction
    · simp only [hp,hq,ite_false] at he
      have H := Sum.inl.inj he
      have hs : shrink s a p=shrink s a q := congrArg Prod.fst H
      have ht : decide (a∈p.1.1 ∨ a∈p.1.2) = decide (a∈q.1.1 ∨ a∈q.1.2) := congrArg Prod.snd H
      have htag : (a∈p.1.1 ∨ a∈p.1.2) ↔ (a∈q.1.1 ∨ a∈q.1.2) := by
        simp only [decide_eq_decide] at ht
        exact ht
      by_cases pp : a∈p.1.1 <;> by_cases qq : a∈q.1.1
      · exact reassemble (congrArg Subtype.val hs) (iff_of_true pp qq)
          (iff_of_false (disjoint p pp) (disjoint q qq))
      · exact False.elim (hp ⟨pp,both_directions maximal pp ((htag.mp (Or.inl pp)).resolve_left qq) hs⟩)
      · exact False.elim (hq ⟨qq,both_directions maximal qq ((htag.mpr (Or.inl qq)).resolve_left pp) hs.symm⟩)
      · apply reassemble (congrArg Subtype.val hs) (iff_of_false pp qq)
        simpa [pp,qq] using htag

variable [Finite α]

theorem recurrence (s : Finset α) (a : α) (maximal : ∀ y∈s, ¬ a<y) :
    Nat.card (Profile s) ≤ 2*Nat.card (Profile (s.erase a))+1 := by
  have h := Nat.card_le_card_of_injective (encode s a) (encode_injective s a maximal)
  rw [Nat.card_sum,Nat.card_prod] at h
  have hb : Nat.card Bool=2 := by simp [Nat.card_eq_fintype_card]
  have hu : Nat.card Unit=1 := by simp [Nat.card_eq_fintype_card]
  rw [hb,hu] at h
  simpa [Nat.mul_comm] using h

theorem cardinal_bound (s : Finset α) :
    Nat.card (Profile s)≤2^(s.card+1)-1 := by
  by_cases h : s.Nonempty
  · obtain ⟨a,hmax⟩ := Finset.exists_maximal h
    have ha : a∈s := hmax.1
    have hnot : ∀ y∈s, ¬ a<y := by
      intro y hy hl
      exact not_le_of_gt hl (hmax.2 hy hl.le)
    have hr := recurrence s a hnot
    have hi := cardinal_bound (s.erase a)
    have hx : (s.erase a).card+1=s.card := by
      rw [Finset.card_erase_of_mem ha]
      have : 0<s.card := Finset.card_pos.mpr h
      omega
    rw [hx] at hi
    rw [pow_add,pow_one]
    have hp : 0 < 2^s.card := by positivity
    omega
  · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst s
    have hb := Nat.card_le_card_of_injective (fun _ : Profile (∅ : Finset α) => ()) ?_
    · simpa [Nat.card_eq_fintype_card] using hb
    · intro p q _
      apply Subtype.ext
      exact Prod.ext ((Finset.subset_empty.mp p.2.1).trans (Finset.subset_empty.mp q.2.1).symm)
        ((Finset.subset_empty.mp p.2.2.1).trans (Finset.subset_empty.mp q.2.2.1).symm)
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem ha

/-- Each singleton occupies a slot in both role families and each
pair occupies one lower and one upper slot. The slot inequality follows
from the one-per-profile argument at the probability layer. -/
theorem residual_roles_bound (s : Finset α) (singles pairs : ℕ)
    (slots : singles + pairs ≤ Nat.card (Profile s)) :
    s.card + singles + 2 * pairs ≤ s.card + 2 * (2 ^ (s.card + 1) - 1) := by
  have h := cardinal_bound s
  omega

#print axioms residual_roles_bound
#print axioms encode_injective
#print axioms recurrence
#print axioms cardinal_bound
end SignedProfileBound
