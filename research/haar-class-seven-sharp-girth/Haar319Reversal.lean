import Haar319Roster
namespace Haar319.Reversal

theorem fold_reverse_cancel {S P : Type} (step : S → P → S)
    (inv : ∀ s p, step (step s p) p = s) (w : List P) (s : S) :
    w.reverse.foldl step (w.foldl step s) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp [List.reverse_cons, List.foldl_append, ih, inv]

theorem nonbacktracking_reverse (w : List (Fin 3))
    (h : nonbacktracking w = true) :
    nonbacktracking w.reverse = true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have hh : a ≠ b ∧ nonbacktracking (b :: w) = true := by
        simpa [nonbacktracking] using h
      rw [List.reverse_cons]
      apply snoc_nonbacktracking _ a (ih hh.2)
      simpa [List.getLast?_reverse] using Ne.symm hh.1

def charge {P : Type} (weight : P → Int) : List P → Int
  | [] => 0
  | p :: w => weight p - charge weight w

theorem charge_append {P : Type} (f : P → Int) (u v : List P) :
    charge f (u ++ v) = charge f u +
      (if u.length % 2 = 0 then charge f v else -charge f v) := by
  induction u with
  | nil => simp [charge]
  | cons p u ih =>
    simp only [List.cons_append, charge, ih, List.length_cons]
    split <;> split <;> omega

theorem charge_reverse {P : Type} (f : P → Int) (w : List P) :
    charge f w.reverse = if w.length % 2 = 0 then -charge f w else charge f w := by
  induction w with
  | nil => simp [charge]
  | cons p w ih =>
    simp only [List.reverse_cons, charge_append, List.length_reverse, charge, ih,
      List.length_cons, Int.sub_zero]
    split <;> split <;> simp_all <;> omega

def kept {P : Type} (fa fb : P → Int) (w : List P) : Prop :=
    0 < charge fa w ∨ (charge fa w = 0 ∧ 0 ≤ charge fb w)

theorem kept_or_reverse {P : Type} (fa fb : P → Int) (w : List P)
    (he : w.length % 2 = 0) : kept fa fb w ∨ kept fa fb w.reverse := by
  unfold kept
  simp only [charge_reverse, he, ite_true]
  omega

#print axioms fold_reverse_cancel
#print axioms nonbacktracking_reverse
#print axioms charge_reverse
#print axioms kept_or_reverse

theorem fold_transport {S P : Type} (step : S → P → S) (f : S → S)
    (comm : ∀ s p, f (step s p) = step (f s) p) (w : List P) (s : S) :
    f (w.foldl step s) = w.foldl step (f s) := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    simpa only [List.foldl_cons, comm] using ih (step s p)

theorem reverse_collision {S P : Type} (step : S → P → S)
    (inv : ∀ s p, step (step s p) p = s) (s : S) (a b : List P)
    (eq : a.foldl step s = b.foldl step s) (f : S → S)
    (comm : ∀ v p, f (step v p) = step (f v) p)
    (norm : f (a.foldl step s) = s) :
    a.reverse.foldl step s = b.reverse.foldl step s := by
  have aa := congrArg f (fold_reverse_cancel step inv a s)
  have bb := congrArg f (fold_reverse_cancel step inv b s)
  rw [fold_transport step f comm, norm] at aa
  rw [fold_transport step f comm, ← eq, norm] at bb
  exact aa.trans bb.symm

theorem window251 (a b c d : Int)
    (ha : -11 ≤ a ∧ a ≤ 11) (hb : -11 ≤ b ∧ b ≤ 11)
    (hc : -11 ≤ c ∧ c ≤ 11) (hd : -11 ≤ d ∧ d ≤ 11)
    (h3 : (a + 3*b) % 251 = (c + 3*d) % 251)
    (h5 : (a + 5*b) % 251 = (c + 5*d) % 251) :
    a = c ∧ b = d := by omega

#print axioms reverse_collision
#print axioms window251

theorem kept_injective_all {S : Type} (step : S → Fin 3 → S) (s : S)
    (fa fb : Fin 3 → Int) (height : Nat) (even : height % 2 = 0)
    (rev_eq : ∀ a b : List (Fin 3), a.length = height → b.length = height →
      a.foldl step s = b.foldl step s → a.reverse.foldl step s = b.reverse.foldl step s)
    (ch_eq : ∀ a b : List (Fin 3), a.length = height → b.length = height →
      a.foldl step s = b.foldl step s → charge fa a = charge fa b ∧ charge fb a = charge fb b)
    (uniq : ∀ a b : List (Fin 3), a.length = height → b.length = height →
      nonbacktracking a = true → nonbacktracking b = true →
      kept fa fb a → kept fa fb b → a.foldl step s = b.foldl step s → a = b)
    (a b : List (Fin 3)) (la : a.length = height) (lb : b.length = height)
    (na : nonbacktracking a = true) (nb : nonbacktracking b = true)
    (eq : a.foldl step s = b.foldl step s) : a = b := by
  have ⟨ca, cb⟩ := ch_eq a b la lb eq
  rcases kept_or_reverse fa fb a (by rw [la]; exact even) with ka | ka
  · have kb : kept fa fb b := by simpa only [kept, ← ca, ← cb] using ka
    exact uniq a b la lb na nb ka kb eq
  · have parA : a.length % 2 = 0 := by rw [la]; exact even
    have parB : b.length % 2 = 0 := by rw [lb]; exact even
    have kb : kept fa fb b.reverse := by
      simpa only [kept, charge_reverse, parA, parB, ite_true, ← ca, ← cb] using ka
    have er := uniq a.reverse b.reverse (by simpa using la) (by simpa using lb)
      (nonbacktracking_reverse a na) (nonbacktracking_reverse b nb) ka kb (rev_eq a b la lb eq)
    simpa using congrArg List.reverse er

#print axioms kept_injective_all
end Haar319.Reversal
