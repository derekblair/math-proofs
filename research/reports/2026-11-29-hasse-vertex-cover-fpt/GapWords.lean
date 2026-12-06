import Mathlib

namespace GapWords

variable {T : Type*} [DecidableEq T]

/-- A word has exactly the designated multiplicities and only allowed types. -/
def Words (allowed : T → Prop) (N : T → ℕ) :=
  {l : List T // (∀ t, l.count t = N t) ∧ (∀ t ∈ l, allowed t)}

def decrement (N : T → ℕ) (j : T) (t : T) : ℕ :=
  N t - if t = j then 1 else 0

def Heads (allowed : T → Prop) (N : T → ℕ) := {j : T // allowed j ∧ 0 < N j}

private theorem sum_count [Fintype T] (l : List T) : (∑ t : T, l.count t) = l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, List.length_cons, ih]
    rw [Finset.sum_ite_eq]
    simp

theorem length_eq [Fintype T] {allowed : T → Prop} {N : T → ℕ}
    (w : Words allowed N) : w.val.length = ∑ t, N t := by
  rw [← sum_count w.val]
  exact Finset.sum_congr rfl (fun t _ => w.property.1 t)

noncomputable instance finiteWords [Fintype T] (allowed : T → Prop) (N : T → ℕ) :
    Fintype (Words allowed N) :=
  Fintype.ofInjective
    (fun (w : Words allowed N) (i : Fin (∑ t, N t)) =>
      w.val.get (Fin.cast (length_eq w).symm i))
    (fun a b e => by
      apply Subtype.ext
      apply List.ext_getElem ((length_eq a).trans (length_eq b).symm)
      intro i ha _
      exact congrFun e ⟨i, length_eq a ▸ ha⟩)

private def prepend {allowed : T → Prop} {N : T → ℕ}
    (p : (j : Heads allowed N) × Words allowed (decrement N j.val)) : Words allowed N := by
  obtain ⟨⟨j, hj⟩, w⟩ := p
  refine ⟨j::w.val, ?_, ?_⟩
  · intro t
    by_cases e : t = j
    · subst t
      simp only [List.count_cons_self, w.property.1, decrement, ite_true]
      omega
    · rw [List.count_cons_of_ne (Ne.symm e), w.property.1]
      simp [decrement, e]
  · intro t ht
    rcases List.mem_cons.mp ht with h | h
    · exact h ▸ hj.1
    · exact w.property.2 t h

private def unprepend {allowed : T → Prop} {N : T → ℕ}
    (hne : N ≠ fun _ => 0) (w : Words allowed N) :
    (j : Heads allowed N) × Words allowed (decrement N j.val) := by
  obtain ⟨l, prop⟩ := w
  have hl := prop.1
  have ha := prop.2
  cases l with
  | nil =>
    exact False.elim (hne (funext (fun t => (hl t).symm)))
  | cons j l =>
    have hj : 0 < N j := hl j ▸ List.count_pos_iff.mpr List.mem_cons_self
    refine ⟨⟨j, ha j List.mem_cons_self, hj⟩, ⟨l, ?_, ?_⟩⟩
    · intro t
      by_cases e : t = j
      · subst t
        have h := hl j
        rw [List.count_cons_self] at h
        simp [decrement]
        omega
      · have h := hl t
        rw [List.count_cons_of_ne (Ne.symm e)] at h
        simpa [decrement, e] using h
    · intro t ht
      exact ha t (List.mem_cons_of_mem _ ht)

/-- Nonzero populations have a unique first-letter class and uniquely determined
tail.  Conversely every allowed positive type and valid decremented word
constructs a valid original word. Distinct head classes are disjoint. -/
def firstLetterEquiv (allowed : T → Prop) (N : T → ℕ)
    (hne : N ≠ fun _ => 0) :
    Words allowed N ≃ ((j : Heads allowed N) × Words allowed (decrement N j.val)) where
  toFun := unprepend hne
  invFun := prepend
  left_inv w := by
    obtain ⟨l, hl⟩ := w
    cases l with
    | nil => exact False.elim (hne (funext (fun t => (hl.1 t).symm)))
    | cons j l =>
      rcases hl with ⟨hc, ha⟩
      rfl
  right_inv p := by
    obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := p
    rcases hj with ⟨ha, hp⟩
    rcases hl with ⟨hc, hall⟩
    rfl


instance finiteHeads [Fintype T] (allowed : T → Prop) [DecidablePred allowed]
    (N : T → ℕ) : Fintype (Heads allowed N) :=
  inferInstanceAs (Fintype {j : T // allowed j ∧ 0 < N j})

/-- Exact number of words of the designated population. -/
noncomputable def W [Fintype T] (allowed : T → Prop) (N : T → ℕ) :=
  Fintype.card (Words allowed N)

theorem W_zero [Fintype T] (allowed : T → Prop) : W allowed (fun _ => 0) = 1 := by
  let empty : Words allowed (fun _ => 0) := ⟨[], by simp, by simp⟩
  let hsub : Subsingleton (Words allowed (fun _ => 0)) := ⟨fun a b => by
    apply Subtype.ext
    have ha := length_eq a
    have hb := length_eq b
    simp only [Finset.sum_const_zero] at ha hb
    rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]⟩
  let u : Unique (Words allowed (fun _ => 0)) := ⟨⟨empty⟩, fun x => hsub.elim x empty⟩
  exact @Fintype.card_unique _ u (finiteWords allowed (fun _ => 0))

theorem W_nonzero [Fintype T] (allowed : T → Prop) [DecidablePred allowed]
    (N : T → ℕ) (hne : N ≠ fun _ => 0) :
    W allowed N = ∑ j ∈ Finset.univ.filter (fun j => allowed j ∧ 0 < N j),
      W allowed (decrement N j) := by
  unfold W
  rw [Fintype.card_congr (firstLetterEquiv allowed N hne), Fintype.card_sigma]
  symm
  exact Finset.sum_subtype _ (fun j => by simp) _

/-- First-letter recurrence with zero-population baseline, valid uniformly. -/
theorem W_recurrence [Fintype T] (allowed : T → Prop) [DecidablePred allowed]
    (N : T → ℕ) :
    W allowed N = (if N = (fun _ => 0) then 1 else 0) +
      ∑ j ∈ Finset.univ.filter (fun j => allowed j ∧ 0 < N j),
        W allowed (decrement N j) := by
  by_cases h : N = (fun _ => 0)
  · subst N
    simp [W_zero]
  · simp only [h, ite_false, Nat.zero_add]
    exact W_nonzero allowed N h

#print axioms W_recurrence
#print axioms firstLetterEquiv
end GapWords
